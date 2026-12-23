// Run with Node.js. Each cell gives [next state, reply]; the opening is always C.
import assert from 'node:assert/strict';
const inputs = ['C', 'D'];
const original = [
  { C: [0,'C'], D: [2,'D'] },
  { C: [3,'D'], D: [0,'C'] },
  { C: [2,'D'], D: [1,'C'] },
  { C: [3,'D'], D: [1,'D'] },
];

// State labels are parent state and trailing cooperation count. The full
// machine counts up to k; the repaired machines keep just the necessary count.
function build(k, design) {
  const table = design === 'full' ? [] : structuredClone(original);
  const labels = new Map(), queue = [];
  function index(s, count) {
    if (design !== 'full') count = s < 2 ? 0 : Math.min(k - 1, count);
    const label = `${s}:${count}`;
    if (!labels.has(label)) {
      const reuse = design === 'one' ? s === 0 : design === 'two' ? s !== 3 : design !== 'full';
      const i = reuse && count === (s === 3 && k > 1 ? 1 : 0) ? s : table.length;
      table[i] = {};
      labels.set(label, i);
      queue.push([i, s, count]);
    }
    return labels.get(label);
  }
  assert.equal(index(0, 0), 0);
  for (const [i, s, count] of queue) for (const x of inputs) {
    const [next, old] = original[s][x];
    const n = x === 'C' ? Math.min(count + 1, k) : 0;
    table[i][x] = [index(next, n), n === k ? 'C' : old];
  }
  return table;
}

function minimum(table) {
  let groups = table.map(() => 0);
  for (;;) {
    const ids = new Map();
    const next = table.map(row => {
      const key = inputs.map(x => row[x][1] + groups[row[x][0]]).join(',');
      if (!ids.has(key)) ids.set(key, ids.size);
      return ids.get(key);
    });
    if (groups.every((g, i) => g === next[i])) return ids.size;
    groups = next;
  }
}

let states = 0, transitions = 0;
const disagreements = [];
for (let k = 1; k <= 64; ++k) {
  const full = build(k, 'full');
  const needed = minimum(full);
  assert.equal(needed, Math.max(4, 2*k + 1));
  states += needed;
  for (const design of k === 1 ? ['minimum', 'two', 'one'] : ['minimum', 'one']) {
    const table = build(k, design);
    const edits = original.flatMap((row, i) => inputs.filter(x => String(row[x]) !== String(table[i][x])));
    assert.equal(edits.length, design === 'one' ? 1 : design === 'two' || k > 1 ? 2 : 3);
    assert.equal(table.length, needed + (design === 'one' ? 3 : design === 'two' ? 1 : 0));
    const pairs = new Map([['0:0', [0,0]]]);
    for (const [a,b] of pairs.values()) for (const x of inputs) {
      const [u, required] = full[a][x], [v, actual] = table[b][x];
      if (actual !== required) disagreements.push({k, design, a, b, x, actual, required});
      pairs.set(`${u}:${v}`, [u,v]);
      ++transitions;
    }
  }
}
console.log({states, transitions, disagreements: disagreements.length});
assert.deepEqual(disagreements, []);
