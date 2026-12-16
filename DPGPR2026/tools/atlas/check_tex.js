// Render every math snippet of the explanations with KaTeX; report the failures.
// Usage: node check_tex.js [SNIPPETS.json [MACROS.js ...]], by default tex-snippets.json of this folder;
// with DISPLAY=1 in the environment the snippets are rendered as displays; with LOCAL_LINKS=1
// \href to a place in the page (#...) is trusted, as in the article view of an atlas.
const path = require('path');
const katex = require(path.join(__dirname, '..', '..', 'atlas', 'vendor', 'katex', 'katex.min.js'));
global.window = {}; require(path.join(__dirname, '..', '..', 'atlas', 'macros.js'));
// further macro files (as the page of an atlas loads them after macros.js): node check_tex.js SNIPPETS.json MACROS.js ...
for (const f of process.argv.slice(3)) require(path.resolve(f));
const snippets = require(process.argv[2] ? path.resolve(process.argv[2]) : './tex-snippets.json');
let bad = 0;
for (const t of snippets) {
  try {
    const h = katex.renderToString(t, { displayMode: !!process.env.DISPLAY, macros: Object.assign({}, window.ATLAS_MACROS), throwOnError: true, strict: 'ignore',
      trust: process.env.LOCAL_LINKS ? (c) => c.command === '\\href' && /^#/.test(c.url) : false });
    // a command KaTeX does not trust (\href, \url, ...) is printed in the error colour without an exception
    if (h.includes('#cc0000')) throw new Error('untrusted command, printed in red');
  }
  catch (e) { bad++; console.log('FAIL:', t.slice(0, 160), '\n   ', String(e.message).slice(0, 160)); }
}
console.log(snippets.length + ' snippets, ' + bad + ' failures');
