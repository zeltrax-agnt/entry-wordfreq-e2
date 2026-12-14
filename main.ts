// Fastest top-10 word frequency: single pass over the input bytes.
// Words of up to 11 letters pack exactly into a base-27 integer key
// (digits 1..26, 27^11 < 2^53), so no string is allocated per word.
// Length <= 3 uses direct counters indexed by the key; length 4..11
// uses an open-addressing hash table in typed arrays keyed by the
// packed integer; longer words use a separate table storing
// offset/length/hash, with an exact byte comparison on a hash match.
// Selection is one pass over the distinct entries maintaining the
// top 10 ordered by count desc, then lexicographic asc: a packed
// key multiplied by 27^(11-len) is lexicographically ordered.
function main() {
  const fs = require('fs');
  const inDir = process.env.MAKEFUN_INPUT_DIR || '/input';
  const outDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
  const name = fs.readdirSync(inDir)[0];
  const raw = fs.readFileSync(inDir + '/' + name);
  const buf = new Uint8Array(raw.buffer, raw.byteOffset, raw.length);
  const n = buf.length;
  const direct = new Uint32Array(19683);
  const shortCodes = new Uint16Array(19683);
  let shortD = 0;
  let cap = 8192;
  while (cap < n / 8 && cap < 262144) cap *= 2;
  let mask = cap - 1;
  let shift = 32 - Math.log2(cap);
  let keys = new Float64Array(cap);
  let counts = new Uint32Array(cap);
  let slots = new Int32Array(cap);
  let D = 0;
  let growAt = cap * 0.7;
  let lcap = 1024, lmask = 1023, lshift = 22;
  let loffs = new Int32Array(lcap);
  let llens = new Int32Array(lcap);
  let lhash = new Int32Array(lcap);
  let lcounts = new Uint32Array(lcap);
  let lslots = new Int32Array(lcap);
  let lD = 0;
  let lgrowAt = lcap / 2;
  function grow() {
    const ncap = cap * 2;
    const nk = new Float64Array(ncap), nc = new Uint32Array(ncap);
    const nmask = ncap - 1, nshift = shift - 1;
    for (let j = 0; j < D; j++) {
      const s = slots[j], code = keys[s];
      let idx = (Math.imul(code, 2654435761) >>> nshift) & nmask;
      while (nk[idx] !== 0) idx = (idx + 1) & nmask;
      nk[idx] = code; nc[idx] = counts[s]; slots[j] = idx;
    }
    cap = ncap; mask = nmask; shift = nshift; keys = nk; counts = nc; growAt = cap * 0.7;
    const ns = new Int32Array(cap); ns.set(slots.subarray(0, D)); slots = ns;
  }
  function lgrow() {
    const ncap = lcap * 2;
    const no = new Int32Array(ncap), nl = new Int32Array(ncap), nh = new Int32Array(ncap);
    const nc = new Uint32Array(ncap);
    const nmask = ncap - 1, nshift = lshift - 1;
    for (let j = 0; j < lD; j++) {
      const s = lslots[j];
      let idx = (Math.imul(lhash[s], 2654435761) >>> nshift) & nmask;
      while (no[idx] !== 0) idx = (idx + 1) & nmask;
      no[idx] = loffs[s]; nl[idx] = llens[s]; nh[idx] = lhash[s]; nc[idx] = lcounts[s];
      lslots[j] = idx;
    }
    lcap = ncap; lmask = nmask; lshift = nshift; lgrowAt = lcap / 2;
    loffs = no; llens = nl; lhash = nh; lcounts = nc;
    const ns = new Int32Array(lcap); ns.set(lslots.subarray(0, lD)); lslots = ns;
  }
  let i = 0;
  while (i < n) {
    let b = buf[i];
    if (b <= 32) { i++; continue; }
    const s = i;
    let code = 0, cnt = 0;
    while (b > 32 && cnt < 11) { code = code * 27 + (b & 31); i++; cnt++; b = buf[i]; }
    if (b > 32) {
      let h = code | 0;
      while (b > 32) { h = (Math.imul(h, 31) + b) | 0; i++; b = buf[i]; }
      const len = i - s;
      let idx = (Math.imul(h, 2654435761) >>> lshift) & lmask;
      while (true) {
        const o = loffs[idx];
        if (o === 0) {
          loffs[idx] = s + 1; llens[idx] = len; lhash[idx] = h; lcounts[idx] = 1;
          lslots[lD++] = idx;
          if (lD > lgrowAt) lgrow();
          break;
        }
        if (lhash[idx] === h && llens[idx] === len && raw.compare(raw, s, i, o - 1, o - 1 + len) === 0) { lcounts[idx]++; break; }
        idx = (idx + 1) & lmask;
      }
    } else if (cnt <= 3) {
      if (direct[code] === 0) shortCodes[shortD++] = code;
      direct[code]++;
    } else {
      let idx = (Math.imul(code, 2654435761) >>> shift) & mask;
      while (true) {
        const k = keys[idx];
        if (k === code) { counts[idx]++; break; }
        if (k === 0) {
          keys[idx] = code; counts[idx] = 1; slots[D++] = idx;
          if (D > growAt) grow();
          break;
        }
        idx = (idx + 1) & mask;
      }
    }
  }
  const POW27 = [1, 27, 729, 19683, 531441, 14348907, 387420489, 10460353203, 282429536481, 7625597484987, 205891132094649, 5559060566555523];
  const topLex = new Float64Array(10), topCode = new Float64Array(10);
  const topCnt = new Int32Array(10), topOff = new Int32Array(10), topLen = new Int32Array(10);
  let filled = 0;
  function fullLess(off, len, pos) {
    const o2 = topOff[pos], l2 = topLen[pos];
    if (o2 < 0 || off < 0) return len < l2;
    const m = len < l2 ? len : l2;
    for (let j = 0; j < m; j++) { const d = buf[off + j] - buf[o2 + j]; if (d) return d < 0; }
    return len < l2;
  }
  function insertTop(c, lex, code, off, len) {
    let pos;
    if (filled < 10) pos = filled++;
    else if (c > topCnt[9] || (c === topCnt[9] && (lex < topLex[9] || (lex === topLex[9] && fullLess(off, len, 9))))) pos = 9;
    else return;
    while (pos > 0) {
      const pc = topCnt[pos - 1];
      if (c > pc || (c === pc && (lex < topLex[pos - 1] || (lex === topLex[pos - 1] && fullLess(off, len, pos - 1))))) {
        topCnt[pos] = pc; topLex[pos] = topLex[pos - 1]; topCode[pos] = topCode[pos - 1]; topOff[pos] = topOff[pos - 1]; topLen[pos] = topLen[pos - 1];
        pos--;
      } else break;
    }
    topCnt[pos] = c; topLex[pos] = lex; topCode[pos] = code; topOff[pos] = off; topLen[pos] = len;
  }
  for (let j = 0; j < shortD; j++) {
    const code = shortCodes[j], c = direct[code];
    if (filled < 10 || c >= topCnt[9]) {
      const len = code < 27 ? 1 : code < 729 ? 2 : 3;
      const lex = code * POW27[11 - len];
      if (filled < 10 || c > topCnt[9] || lex <= topLex[9]) insertTop(c, lex, code, -1, len);
    }
  }
  for (let j = 0; j < D; j++) {
    const s2 = slots[j], c = counts[s2];
    if (filled < 10 || c >= topCnt[9]) {
      const code = keys[s2];
      const len = code < 531441 ? 4 : code < 14348907 ? 5 : code < 387420489 ? 6 : code < 10460353203 ? 7 : code < 282429536481 ? 8 : code < 7625597484987 ? 9 : code < 205891132094649 ? 10 : 11;
      const lex = code * POW27[11 - len];
      if (filled < 10 || c > topCnt[9] || lex <= topLex[9]) insertTop(c, lex, code, -1, len);
    }
  }
  for (let j = 0; j < lD; j++) {
    const s2 = lslots[j], c = lcounts[s2];
    if (filled < 10 || c >= topCnt[9]) {
      const off = loffs[s2] - 1;
      let pref = 0;
      for (let x = 0; x < 11; x++) pref = pref * 27 + (buf[off + x] & 31);
      if (filled < 10 || c > topCnt[9] || pref <= topLex[9]) insertTop(c, pref, pref, off, llens[s2]);
    }
  }
  let out = '';
  for (let j = 0; j < filled; j++) {
    let word;
    if (topOff[j] >= 0) word = raw.toString('latin1', topOff[j], topOff[j] + topLen[j]);
    else {
      let code = topCode[j];
      const chars = new Array(topLen[j]);
      for (let x = topLen[j] - 1; x >= 0; x--) { const d = code % 27; chars[x] = String.fromCharCode(d + 96); code = (code - d) / 27; }
      word = chars.join('');
    }
    out += word + ' ' + topCnt[j] + '\n';
  }
  fs.writeFileSync(outDir + '/' + name.slice(0, -3) + '.out', out);
}
main();
