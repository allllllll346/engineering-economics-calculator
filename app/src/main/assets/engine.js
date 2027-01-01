/*
 * 工程经济学计算器 · 表达式引擎
 * 纯 JS，无依赖，可离线运行（WebView / 浏览器 / Node 通用）
 *
 * 支持写法：
 *   3000*(F/A,6%,10)          教材写法
 *   3000*(FA,6%,10)           简写
 *   3000*FA(6,10)             函数式
 *   3000*((1.06^10-1)/0.06)   原始公式
 *   P=1000; i=6%; n=5; F=P*(F/P,i,n)   变量与多语句
 */
(function (root, factory) {
  var api = factory();
  if (typeof module === 'object' && module.exports) module.exports = api;
  else root.EconEngine = api;
})(typeof globalThis !== 'undefined' ? globalThis : this, function () {
  'use strict';

  /* ============ 折旧辅助 ============ */
  // MACRS 动产印刷率表（%，GDS 半年惯例）。3/5/7/10 年类考试直接查表，用印刷值
  var MACRS_TABLE = {
    3: [33.33, 44.45, 14.81, 7.41],
    5: [20, 32, 19.2, 11.52, 11.52, 5.76],
    7: [14.29, 24.49, 17.49, 12.49, 8.93, 8.92, 8.93, 4.46],
    10: [10, 18, 14.4, 11.52, 9.22, 7.37, 6.55, 6.55, 6.56, 6.55, 3.28]
  };

  // 按「期」递推生成率：第 1 期与第 N+1 期各占 0.5 年，中间每期 1 年。
  // 每期取「余额递减额」与「直线额」中的较大者，且不超过剩余余额。
  function macrsDynamic(N, factor) {
    var a = factor / N, R = 1, s = 0, out = [];
    for (var k = 1; k <= N + 1; k++) {
      var dur = (k === 1 || k === N + 1) ? 0.5 : 1;
      var L = N - s;
      var ddb = a * R * dur;
      var sl = R * dur / L;
      var r = ddb > sl ? ddb : sl;
      if (r > R) r = R;
      out.push(r * 100);
      R -= r;
      s += dur;
    }
    return out;
  }

  function macrsRates(cls) {
    cls = Math.round(cls);
    if (Object.prototype.hasOwnProperty.call(MACRS_TABLE, cls)) return MACRS_TABLE[cls];
    if (cls === 15) return macrsDynamic(15, 1.5);
    if (cls === 20) return macrsDynamic(20, 1.5);
    throw mkErr('MACRS 类别只支持 3 / 5 / 7 / 10 / 15 / 20 年类');
  }

  // 会计口径 DDB：整年起算，α = 2/N，残值只当刹车（BV 不得低于 S）
  function ddbSeries(B, S, N, upto) {
    var a = 2 / N, bv = B, list = [];
    for (var k = 1; k <= N; k++) {
      var d = a * bv;
      if (bv - d < S) d = bv - S;
      if (d < 0) d = 0;
      list.push(d);
      bv -= d;
    }
    return list.slice(0, upto);
  }

  function checkInt(name, v, lo, hi) {
    if (!isFinite(v) || Math.abs(v - Math.round(v)) > 1e-9) {
      throw mkErr(name + ' 要写整数（现在是 ' + v + '）');
    }
    var n = Math.round(v);
    if (n < lo || n > hi) throw mkErr(name + ' 要在 ' + lo + ' ~ ' + hi + ' 之间');
    return n;
  }

  /* ============ 复利系数 ============ */
  var FUNCS = {
    // 一次支付现值 (P/F)
    PF: function (i, n) { return Math.pow(1 + i, -n); },
    // 一次支付终值 (F/P)
    FP: function (i, n) { return Math.pow(1 + i, n); },
    // 年金现值 (P/A)
    PA: function (i, n) { return i === 0 ? n : (1 - Math.pow(1 + i, -n)) / i; },
    // 资本回收 (A/P)
    AP: function (i, n) { return i === 0 ? 1 / n : i * Math.pow(1 + i, n) / (Math.pow(1 + i, n) - 1); },
    // 年金终值 (F/A)
    FA: function (i, n) { return i === 0 ? n : (Math.pow(1 + i, n) - 1) / i; },
    // 偿债基金 (A/F)
    AF: function (i, n) { return i === 0 ? 1 / n : i / (Math.pow(1 + i, n) - 1); },
    // 等差现值 (P/G)
    PG: function (i, n) {
      if (i === 0) return n * (n - 1) / 2;
      return (Math.pow(1 + i, n) - 1 - i * n) / (i * i * Math.pow(1 + i, n));
    },
    // 等差年值 (A/G)
    AG: function (i, n) {
      if (i === 0) return (n - 1) / 2;
      return 1 / i - n / (Math.pow(1 + i, n) - 1);
    },
    // 等比（几何）序列现值 (P/A1, g, i, n)：现金流 A1, A1(1+g), A1(1+g)^2, …
    PA1: function (g, i, n) {
      if (Math.abs(i - g) < 1e-12) return n / (1 + i);
      return (1 - Math.pow((1 + g) / (1 + i), n)) / (i - g);
    },
    // 等比（几何）序列终值 (F/A1, g, i, n)
    FA1: function (g, i, n) {
      if (Math.abs(i - g) < 1e-12) return n * Math.pow(1 + i, n - 1);
      return (Math.pow(1 + i, n) - Math.pow(1 + g, n)) / (i - g);
    },
    // 自然指数 e^x（连续复利：i = EXP(r/K) − 1）
    EXP: function (x) { return Math.exp(x); },

    /* —— 第 7 章 效益成本分析 —— */
    // 效益费用比 B/C = B / C，C 是总费用（投资 I ＋ 年费用现值 C′）
    BC: function (B, C) {
      if (!(C > 0)) throw mkErr('B/C 的分母（总费用）要大于 0；总费用 = 投资 + 年费用现值');
      return B / C;
    },
    // 获利指数 PI = (B − C′) / I
    PI: function (B, I, C) {
      if (!(I > 0)) throw mkErr('PI 的分母（投资 I）要大于 0');
      return (B - C) / I;
    },
    // 增量效益费用比 ΔB / ΔC（增序时 ΔC 必须为正）
    DBC: function (dB, dC) {
      if (!(dC > 0)) throw mkErr('增量费用 ΔC 要大于 0，请把成本大的方案放前面作减数');
      return dB / dC;
    },
    // 费用—效果比 C/E
    CER: function (C, E) {
      if (!(E > 0)) throw mkErr('效果 E 要大于 0');
      return C / E;
    },

    /* —— 第 8 章 折旧 —— */
    // 直线法年折旧额 D = (B − S) / N
    SL: function (B, S, N) {
      if (!(N > 0)) throw mkErr('折旧年限 N 要大于 0');
      return (B - S) / N;
    },
    // 直线法第 t 年末账面价值 BV_t = S + (N − t)·D
    BVSL: function (B, S, N, t) {
      if (!(N > 0)) throw mkErr('折旧年限 N 要大于 0');
      return S + (N - t) * (B - S) / N;
    },
    // 双倍余额递减（会计口径）第 t 年折旧额
    DDB: function (B, S, N, t) {
      if (!(N > 0)) throw mkErr('折旧年限 N 要大于 0');
      var n = checkInt('t', t, 1, Math.round(N));
      return ddbSeries(B, S, N, n)[n - 1];
    },
    // 双倍余额递减第 t 年末账面价值
    BVDB: function (B, S, N, t) {
      if (!(N > 0)) throw mkErr('折旧年限 N 要大于 0');
      var n = checkInt('t', t, 1, Math.round(N));
      var list = ddbSeries(B, S, N, n), bv = B;
      for (var k = 0; k < n; k++) bv -= list[k];
      return bv;
    },
    // MACRS 动产第 t 年折旧率（百分数，如 14.29）
    MR: function (cls, t) {
      var rates = macrsRates(cls);
      return rates[checkInt('t', t, 1, rates.length) - 1];
    },
    // MACRS 动产第 t 年折旧额
    MACRS: function (B, cls, t) {
      var rates = macrsRates(cls);
      return B * rates[checkInt('t', t, 1, rates.length) - 1] / 100;
    },
    // MACRS 前 t 年累计折旧率（百分数）
    MSUM: function (cls, t) {
      var rates = macrsRates(cls);
      var n = checkInt('t', t, 1, rates.length), s = 0;
      for (var k = 0; k < n; k++) s += rates[k];
      return s;
    },
    // 不动产月中惯例：取得年的折旧额，m = 取得月份
    RE1: function (B, life, m) {
      if (!(life > 0)) throw mkErr('折旧寿命要大于 0');
      var mm = checkInt('取得月份', m, 1, 12);
      return B / life * (12 - mm + 0.5) / 12;
    },
    // 不动产月中惯例：处置年的折旧额，m = 处置月份
    REN: function (B, life, m) {
      if (!(life > 0)) throw mkErr('折旧寿命要大于 0');
      var mm = checkInt('处置月份', m, 1, 12);
      return B / life * (mm - 0.5) / 12;
    },
    // 以旧换新的折旧基数 = 标价 + (旧设备账面价值 − 折价)
    BASETR: function (price, oldBV, trade) {
      return price + oldBV - trade;
    },
    // 处置损益 = 售价 − 账面价值（正为收益，负为损失）
    GAIN: function (sell, BV) {
      return sell - BV;
    }
  };

  var FUNC_DESC = {
    PF: '一次支付现值 (P/F)',
    FP: '一次支付终值 (F/P)',
    PA: '年金现值 (P/A)',
    AP: '资本回收 (A/P)',
    FA: '年金终值 (F/A)',
    AF: '偿债基金 (A/F)',
    PG: '等差现值 (P/G)',
    AG: '等差年值 (A/G)',
    PA1: '等比序列现值 (P/A1, g, i, n)',
    FA1: '等比序列终值 (F/A1, g, i, n)',
    EXP: '自然指数 e^x',
    BC: '效益费用比 B/C',
    PI: '获利指数 PI',
    DBC: '增量效益费用比 ΔB/ΔC',
    CER: '费用—效果比 C/E',
    SL: '直线法年折旧额',
    BVSL: '直线法账面价值 BV_t',
    DDB: '双倍余额递减年折旧额',
    BVDB: '双倍余额递减账面价值',
    MR: 'MACRS 年折旧率（%）',
    MACRS: 'MACRS 年折旧额',
    MSUM: 'MACRS 累计折旧率（%）',
    RE1: '不动产取得年折旧额',
    REN: '不动产处置年折旧额',
    BASETR: '以旧换新折旧基数',
    GAIN: '处置损益'
  };

  /* 参数个数与写法提示（供报错文案使用） */
  var ARITY = {
    PF: 2, FP: 2, PA: 2, AP: 2, FA: 2, AF: 2, PG: 2, AG: 2,
    PA1: 3, FA1: 3, EXP: 1,
    BC: 2, PI: 3, DBC: 2, CER: 2,
    SL: 3, BVSL: 4, DDB: 4, BVDB: 4,
    MR: 2, MACRS: 3, MSUM: 2,
    RE1: 3, REN: 3, BASETR: 3, GAIN: 2
  };

  var SIG = {
    PF: 'PF(i, n)', FP: 'FP(i, n)', PA: 'PA(i, n)', AP: 'AP(i, n)',
    FA: 'FA(i, n)', AF: 'AF(i, n)', PG: 'PG(i, n)', AG: 'AG(i, n)',
    PA1: 'PA1(g, i, n)', FA1: 'FA1(g, i, n)', EXP: 'EXP(x)',
    BC: 'BC(效益 B, 总费用 C)，总费用写成 投资+年费用现值',
    PI: 'PI(效益 B, 投资 I, 年费用现值 C′)',
    DBC: 'DBC(增量效益 ΔB, 增量费用 ΔC)',
    CER: 'CER(费用 C, 效果 E)',
    SL: 'SL(原值 B, 残值 S, 年限 N)',
    BVSL: 'BVSL(原值 B, 残值 S, 年限 N, 第 t 年末)',
    DDB: 'DDB(原值 B, 残值 S, 年限 N, 第 t 年)',
    BVDB: 'BVDB(原值 B, 残值 S, 年限 N, 第 t 年末)',
    MR: 'MR(类别, t)，类别取 3 / 5 / 7 / 10 / 15 / 20',
    MACRS: 'MACRS(原值 B, 类别, 第 t 年)',
    MSUM: 'MSUM(类别, 前 t 年)',
    RE1: 'RE1(原值 B, 寿命, 取得月份)',
    REN: 'REN(原值 B, 寿命, 处置月份)',
    BASETR: 'BASETR(标价, 旧设备 BV, 折价)',
    GAIN: 'GAIN(售价, 账面价值 BV)'
  };

  /* 速查表只列八个基本系数，不能遍历整个函数表 */
  var FACTOR_KEYS = ['PF', 'FP', 'PA', 'AP', 'FA', 'AF', 'PG', 'AG'];

  function funcList() {
    return '复利系数 ' + FACTOR_KEYS.join('/') + '、PA1/FA1/EXP' +
      '；效益成本 ' + ['BC', 'PI', 'DBC', 'CER'].join('/') +
      '；折旧 ' + ['SL', 'BVSL', 'DDB', 'BVDB', 'MR', 'MACRS', 'MSUM', 'RE1', 'REN', 'BASETR', 'GAIN'].join('/');
  }

  /* ============ 预处理 ============ */
  var FULLMAP = {
    '（': '(', '）': ')', '，': ',', '％': '%', '＋': '+', '－': '-',
    '＊': '*', '／': '/', '＾': '^', '＝': '=', '；': ';', '　': ' ',
    '【': '(', '】': ')'
  };

  function normalize(text) {
    var s = String(text == null ? '' : text);
    var out = '';
    for (var k = 0; k < s.length; k++) {
      var c = s.charAt(k);
      out += (FULLMAP[c] || c);
    }
    // (P/A1,5%,10%,10) -> PA1(5%,10%,10)  先处理带 1 的，避免被下面的规则拆开
    out = out.replace(/\(\s*([PFpf])\s*\/\s*([Aa])\s*1\s*,/g, function (m, a, b) {
      return (a + b + '1').toUpperCase() + '(';
    });
    // (P/A,6%,10) -> PA(6%,10)
    out = out.replace(/\(\s*([PFAGpfag])\s*\/\s*([PFAGpfag])\s*,/g, function (m, a, b) {
      return (a + b).toUpperCase() + '(';
    });
    // P/A(6%,10) -> PA(6%,10)
    out = out.replace(/([PFAGpfag])\s*\/\s*([PFAGpfag])\s*\(/g, function (m, a, b) {
      return (a + b).toUpperCase() + '(';
    });
    return out;
  }

  // 括号外换行视作语句分隔，括号内换行视作空格
  function splitLines(s) {
    var depth = 0, out = '';
    for (var k = 0; k < s.length; k++) {
      var c = s.charAt(k);
      if (c === '(') depth++;
      else if (c === ')') depth = Math.max(0, depth - 1);
      if (c === '\n' || c === '\r') out += (depth > 0 ? ' ' : ';');
      else out += c;
    }
    return out;
  }

  /* ============ 词法 ============ */
  var TOKEN_RE = /([0-9]+(?:\.[0-9]+)?(?:[eE][+\-]?[0-9]+)?)|([A-Za-z_\u4e00-\u9fa5][A-Za-z0-9_\u4e00-\u9fa5]*)|([+\-*/^(),;=%])|(\s+)/g;

  function mkErr(msg) {
    var e = new Error(msg);
    e.isCalc = true;
    return e;
  }

  function tokenize(src) {
    var toks = [], last = 0, m;
    TOKEN_RE.lastIndex = 0;
    while ((m = TOKEN_RE.exec(src)) !== null) {
      if (m.index > last) {
        throw mkErr('无法识别的内容「' + src.slice(last, m.index) + '」');
      }
      last = m.index + m[0].length;
      if (m[4]) continue;
      if (m[1]) toks.push({ t: 'num', v: parseFloat(m[1]) });
      else if (m[2]) toks.push({ t: 'id', v: m[2] });
      else toks.push({ t: 'op', v: m[3] });
    }
    if (last < src.length) throw mkErr('无法识别的内容「' + src.slice(last) + '」');
    return toks;
  }

  /* ============ 语法与求值 ============ */
  function Parser(toks, scope) {
    this.toks = toks;
    this.pos = 0;
    this.scope = scope;
  }
  Parser.prototype.peek = function (k) { return this.toks[this.pos + (k || 0)]; };
  Parser.prototype.next = function () { return this.toks[this.pos++]; };
  Parser.prototype.atEnd = function () { return this.pos >= this.toks.length; };
  Parser.prototype.isOp = function (v) {
    var t = this.peek();
    return !!t && t.t === 'op' && t.v === v;
  };

  function parseExpr(p) { return parseAdd(p); }

  function parseAdd(p) {
    var v = parseMul(p);
    while (p.isOp('+') || p.isOp('-')) {
      var op = p.next().v;
      var r = parseMul(p);
      v = op === '+' ? v + r : v - r;
    }
    return v;
  }

  // 省略乘号：数字/右括号后直接跟变量或左括号，如 45400(P/F,15%,1)、2EXP(1)
  function startsImplicit(p) {
    var t = p.peek();
    if (!t) return false;
    if (t.t === 'id') return true;
    if (t.t === 'op' && t.v === '(') return true;
    return false;
  }

  function parseMul(p) {
    var v = parseUnary(p);
    for (;;) {
      if (p.isOp('*') || p.isOp('/')) {
        var op = p.next().v;
        var r = parseUnary(p);
        if (op === '/') {
          if (r === 0) throw mkErr('除数为 0，无法计算');
          v = v / r;
        } else {
          v = v * r;
        }
      } else if (startsImplicit(p)) {
        v = v * parseUnary(p);
      } else {
        break;
      }
    }
    return v;
  }

  function parseUnary(p) {
    var v;
    if (p.isOp('-')) { p.next(); v = -parseUnary(p); }
    else if (p.isOp('+')) { p.next(); v = parseUnary(p); }
    else v = parsePower(p);
    while (p.isOp('%')) { p.next(); v = v / 100; }
    return v;
  }

  function parsePower(p) {
    var base = parsePrimary(p);
    if (p.isOp('^')) {
      p.next();
      return Math.pow(base, parseUnary(p));
    }
    return base;
  }

  function parsePrimary(p) {
    var t = p.peek();
    if (!t) throw mkErr('表达式不完整，末尾缺少数字或括号');

    if (t.t === 'num') { p.next(); return t.v; }

    if (t.t === 'id') {
      p.next();
      if (p.isOp('(')) {
        p.next();
        var args = [];
        if (!p.isOp(')')) {
          args.push(parseExpr(p));
          while (p.isOp(',')) { p.next(); args.push(parseExpr(p)); }
        }
        if (!p.isOp(')')) throw mkErr('函数「' + t.v + '」缺少右括号');
        p.next();
        var name = t.v.toUpperCase();
        var fn = FUNCS[name];
        if (!fn) throw mkErr('未知函数「' + t.v + '」（可用：' + funcList() + '）');
        var need = ARITY[name] || 2;
        if (args.length !== need) {
          throw mkErr('函数「' + name + '」需要 ' + need + ' 个参数，写法：' + (SIG[name] || name));
        }
        var val = fn.apply(null, args);
        if (!isFinite(val)) throw mkErr('函数「' + name + '」计算结果无效');
        return val;
      }
      if (Object.prototype.hasOwnProperty.call(p.scope, t.v)) return p.scope[t.v];
      throw mkErr('未定义变量「' + t.v + '」，请先用 “' + t.v + ' = 数值” 赋值');
    }

    if (t.t === 'op' && t.v === '(') {
      p.next();
      var v = parseExpr(p);
      if (!p.isOp(')')) throw mkErr('括号不匹配，缺少右括号');
      p.next();
      return v;
    }

    if (t.t === 'op') throw mkErr('符号「' + t.v + '」位置不对');
    throw mkErr('无法解析「' + t.v + '」');
  }

  function parseStatement(p) {
    var t0 = p.peek(), t1 = p.peek(1);
    if (t0 && t0.t === 'id' && t1 && t1.t === 'op' && t1.v === '=') {
      var name = p.next().v;
      p.next();
      var val = parseExpr(p);
      p.scope[name] = val;
      return { type: 'assign', name: name, value: val };
    }
    return { type: 'expr', value: parseExpr(p) };
  }

  function run(text) {
    var src = splitLines(normalize(text));
    if (!src.replace(/[;\s]/g, '')) throw mkErr('请输入表达式');
    var toks = tokenize(src);
    var scope = {};
    var p = new Parser(toks, scope);
    var results = [];
    while (!p.atEnd()) {
      if (p.isOp(';')) { p.next(); continue; }
      results.push(parseStatement(p));
      if (p.atEnd()) break;
      if (!p.isOp(';')) {
        var bad = p.peek();
        throw mkErr('这里多了内容「' + (bad ? bad.v : '') + '」，两句之间要用分号隔开');
      }
      p.next();
    }
    if (!results.length) throw mkErr('请输入表达式');
    var final = results[results.length - 1].value;
    if (!isFinite(final)) throw mkErr('结果不是有限数值');
    return { final: final, statements: results, normalized: src, scope: scope };
  }

  /* ============ 输出格式 ============ */
  function fmt(v, d) {
    if (typeof v !== 'number' || !isFinite(v)) return String(v);
    var abs = Math.abs(v);
    if (abs !== 0 && (abs >= 1e13 || abs < 1e-7)) return v.toExponential(4);
    var fixed = v.toFixed(d == null ? 2 : d);
    var sign = '';
    if (fixed.charAt(0) === '-') { sign = '-'; fixed = fixed.slice(1); }
    var parts = fixed.split('.');
    parts[0] = parts[0].replace(/\B(?=(\d{3})+(?!\d))/g, ',');
    return sign + parts.join('.');
  }

  /* ============ 单变量方程求解 ============ */
  // 在对数网格上取样，避免漏掉 i=0.03 这类小量级根
  function buildGrid() {
    var pts = [0, 1, -1];
    for (var e = -6; e <= 8; e++) {
      var p = Math.pow(10, e);
      pts.push(p, -p);
    }
    pts.sort(function (a, b) { return a - b; });
    var uniq = [pts[0]];
    for (var k = 1; k < pts.length; k++) {
      if (pts[k] !== uniq[uniq.length - 1]) uniq.push(pts[k]);
    }
    return uniq;
  }

  // 同一根的唯一性判定：相对容差，避免同一个根被判成两个
  function isSameRoot(a, b) {
    return Math.abs(a - b) <= 1e-7 * (1 + Math.abs(a)) || Math.abs(a - b) <= 1e-12;
  }

  function solve(varName, eqText, lo, hi) {
    // 方程里若还带等号（直接传原始文本时），先转成「左 − 右」
    var eq = String(eqText);
    var ei = eq.indexOf('=');
    eq = ei >= 0 ? '(' + eq.slice(0, ei) + ')-(' + eq.slice(ei + 1) + ')' : '(' + eq + ')';

    // 方程里如果压根没有这个未知数，任何扫描都不会有根，先把准确的提示给出来
    var escVar = String(varName).replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
    var varRe = new RegExp('(^|[^A-Za-z0-9_\\u4e00-\\u9fa5])' + escVar + '($|[^A-Za-z0-9_\\u4e00-\\u9fa5])');
    if (!varRe.test(eq)) {
      return {
        ok: false,
        message: '方程里没有出现「' + varName + '」，无法对它反解。请检查未知数名字有没有写错，' +
          '或者方程里是不是漏掉了这个量。'
      };
    }

    function safeF(x) {
      try {
        var r = run(varName + '=' + x + ';' + eq);
        return r.final;
      } catch (e) {
        return NaN;
      }
    }

    function bisect(a, b, fa) {
      var it = 0, mid, fm;
      while (it < 300) {
        mid = (a + b) / 2;
        if (mid === a || mid === b) break;
        fm = safeF(mid);
        if (fm === 0) { a = mid; b = mid; break; }
        if (!isFinite(fm)) { a = mid; it++; continue; }
        if ((fm > 0) === (fa > 0)) { a = mid; fa = fm; } else { b = mid; }
        it++;
        if (Math.abs(b - a) <= 1e-13 * (1 + Math.abs(mid))) break;
      }
      return { v: (a + b) / 2, it: it };
    }

    // 在给定点列上找出全部根：变号区间 + 「点值恰好为 0」（局部相对容差）
    function scan(pts) {
      var f = new Array(pts.length), k;
      for (k = 0; k < pts.length; k++) f[k] = safeF(pts[k]);

      var roots = [], iters = 0, zeroRun = [];

      function add(r) {
        for (var q = 0; q < roots.length; q++) if (isSameRoot(roots[q], r)) return;
        roots.push(r);
      }

      function flushZero() {
        if (!zeroRun.length) return;
        var bi = zeroRun[0];
        for (var q = 1; q < zeroRun.length; q++) {
          if (Math.abs(f[zeroRun[q]]) < Math.abs(f[bi])) bi = zeroRun[q];
        }
        add(pts[bi]);
        zeroRun = [];
      }

      for (k = 0; k < pts.length - 1; k++) {
        var v1 = f[k], v2 = f[k + 1];
        if (!isFinite(v1) || !isFinite(v2)) continue;
        var vp = k > 0 ? f[k - 1] : v1;
        // 容差取相邻点量级的 1e-9，避免把「斜坡上的小值」当成根
        var locTol = 1e-9 * Math.max(1e-12, Math.abs(vp), Math.abs(v2));
        if (Math.abs(v1) <= locTol && Math.abs(v1) <= Math.abs(v2)) { zeroRun.push(k); continue; }
        if (zeroRun.length) flushZero();
        if ((v1 > 0) !== (v2 > 0)) {
          var br = bisect(pts[k], pts[k + 1], v1);
          iters += br.it;
          add(br.v);
        }
      }
      flushZero();
      roots.sort(function (x, y) { return x - y; });
      return { roots: roots, iters: iters };
    }

    // 利率类变量：i ≤ −1 时 (1+i)^N 无经济意义，剔除这些数学解
    var isRate = /^[iIrR]$/.test(varName) || /^irr$/i.test(varName);
    function keep(list) {
      return isRate ? list.filter(function (x) { return x > -1; }) : list;
    }

    var res;
    if (typeof lo === 'number' && isFinite(lo) && typeof hi === 'number' && isFinite(hi) && lo !== hi) {
      var a = Math.min(lo, hi), b = Math.max(lo, hi);
      var pts = [], N = 257;
      for (var k2 = 0; k2 <= N; k2++) pts.push(a + (b - a) * k2 / N);
      res = scan(pts);
      if (!keep(res.roots).length) {
        return {
          ok: false,
          message: '区间 [' + fmt(a, 4) + ', ' + fmt(b, 4) + '] 里没找到解（两端同号说明没穿过 0，也可能根在区间外）'
        };
      }
    } else {
      // 对数网格每段再细分 24 份，保证靠得很近的两个根也能分开
      var grid = buildGrid(), sub = 24, fine = [];
      for (var g = 0; g < grid.length - 1; g++) {
        for (var s = 0; s < sub; s++) fine.push(grid[g] + (grid[g + 1] - grid[g]) * s / sub);
      }
      fine.push(grid[grid.length - 1]);
      res = scan(fine);
      if (!keep(res.roots).length) {
        return {
          ok: false,
          message: '自动扫描没找到解，请给出搜索区间，例如 solve(x, 方程, 0, 200000)'
        };
      }
    }

    var roots = keep(res.roots);
    return {
      ok: true,
      value: roots[0],
      roots: roots,
      count: roots.length,
      residual: safeF(roots[0]),
      iterations: res.iters
    };
  }

  /* ============ 对外接口 ============ */
  return {
    FUNCS: FUNCS,
    FUNC_DESC: FUNC_DESC,
    normalize: normalize,
    evaluate: function (text) {
      try {
        var r = run(text);
        return {
          ok: true,
          value: r.final,
          statements: r.statements,
          normalized: r.normalized
        };
      } catch (e) {
        return { ok: false, message: (e && e.message) || String(e) };
      }
    },
    factors: function (i, n) {
      // 只算八个基本系数：新增的折旧 / 效益成本函数参数个数不同，遍历会直接抛错
      var out = {};
      for (var k = 0; k < FACTOR_KEYS.length; k++) {
        out[FACTOR_KEYS[k]] = FUNCS[FACTOR_KEYS[k]](i, n);
      }
      return out;
    },
    fmt: function (v, d) { return fmt(v, d); },
    fmt2: function (v) { return fmt(v, 2); },
    fmt4: function (v) { return fmt(v, 4); },
    fmtFull: function (v) { return fmt(v, 6); },
    // 供界面绘制 MACRS 率表：返回该类别的逐年率数组（%），不支持的类别返回 null
    macrs: function (cls) {
      try { return macrsRates(cls); } catch (e) { return null; }
    },
    // 自定义年限：按 factor 倍数余额递减转直线递推（半年惯例），返回百分数数组
    macrsN: function (N, factor) {
      try {
        N = Math.round(N);
        if (!(N >= 1 && N <= 50)) return null;
        return macrsDynamic(N, factor || 2);
      } catch (e) { return null; }
    },
    solve: function (varName, eqText, lo, hi) {
      try {
        return solve(varName, eqText, lo, hi);
      } catch (e) {
        return { ok: false, message: (e && e.message) || String(e) };
      }
    }
  };
});
