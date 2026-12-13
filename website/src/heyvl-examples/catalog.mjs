/**
 * The gallery and proof-rule examples use source code from the test suite.
 * Variant IDs are local to an example, and techniques and outcomes describe each variant.
 */
export const categories = [
  {id: 'boolean', label: 'Boolean'},
  {id: 'probabilistic', label: 'Probabilistic'},
];

export const groups = [
  {id: 'random-walks', label: 'Random Walks and Countdowns'},
  {id: 'sampling', label: 'Sampling and Probabilistic Models'},
  {id: 'rewards', label: 'Rewards and Resource Consumption'},
  {id: 'protocols', label: 'Protocols'},
  {id: 'data-structures', label: 'Data Structures'},
];

export const topics = [
  {id: 'ast', label: 'Almost-sure termination'},
  {id: 'past', label: 'Positive almost-sure termination'},
  {id: 'axioms', label: 'Axioms'},
  {id: 'conditioning', label: 'Conditioning'},
  {id: 'continuous', label: 'Continuous distributions'},
  {id: 'expectation', label: 'Expected values'},
  {id: 'moments', label: 'Higher moments'},
  {id: 'runtime', label: 'Expected runtime'},
  {id: 'lists', label: 'Lists'},
  {id: 'probability', label: 'Probability bounds'},
  {id: 'sampling', label: 'Sampling algorithms'},
  {id: 'protocols', label: 'Protocols'},
  {id: 'refutation', label: 'Refutation'},
  {id: 'termination', label: 'Termination'},
  {id: 'trees', label: 'Trees'},
  {id: 'functions', label: 'User-defined functions'},
  {id: 'powers', label: 'Exponentiation'},
];

export const techniques = [
  {id: 'ast', label: '@ast'},
  {id: 'ast-sublevel', label: '@ast_sublevel'},
  {id: 'invariants', label: '@invariant'},
  {id: 'k-induction', label: '@k_induction'},
  {id: 'loop-free', label: 'Loop-free reasoning'},
  {id: 'omega-invariants', label: '@omega_invariant'},
  {id: 'optional-stopping', label: '@ost'},
  {id: 'past', label: '@past'},
  {id: 'recursion', label: 'Recursion'},
  {id: 'unrolling', label: '@unroll'},
];

export const papers = [
  {id: 'bjorner-2019', label: 'Bjørner et al. 2019', title: 'Programming Z3', url: 'https://z3prover.github.io/papers/programmingz3.html'},
  {id: 'bohnenkamp-2003', label: 'Bohnenkamp et al. 2003', title: 'Cost-Optimization of the IPv4 Zeroconf Protocol', url: 'https://doi.org/10.1109/DSN.2003.1209963'},
  {id: 'dargenio-2001', label: 'D’Argenio et al. 2001', title: 'Reachability Analysis of Probabilistic Systems by Successive Refinements', url: 'https://doi.org/10.1007/3-540-44804-7_3'},
  {id: 'helmink-1994', label: 'Helmink et al. 1994', title: 'Proof-Checking a Data Link Protocol', url: 'https://doi.org/10.1007/3-540-58085-9_75'},
  {id: 'kaminski-2016', label: 'Kaminski et al. 2016', title: 'Weakest Precondition Reasoning for Expected Run-Times of Probabilistic Programs', url: 'https://users.dcc.uchile.cl/~folmedo/pubs/2016.ESOP.pdf'},
  {id: 'kaminski-2018', label: 'Kaminski et al. 2018', title: 'Weakest Precondition Reasoning for Expected Runtimes of Randomized Algorithms', url: 'https://doi.org/10.1145/3208102'},
  {id: 'klinkenberg-2025', label: 'Klinkenberg 2025', title: 'Analysis of Probabilistic Programs Using Generating Functions', url: 'https://doi.org/10.18154/RWTH-2025-07571'},
  {id: 'kushilevitz-rabin-1992', label: 'Kushilevitz and Rabin 1992', title: 'Randomized Mutual Exclusion Algorithms Revisited', url: 'https://doi.org/10.1145/135419.135468'},
  {id: 'kwiatkowska-2006', label: 'Kwiatkowska et al. 2006', title: 'Performance Analysis of Probabilistic Timed Automata Using Digital Clocks', url: 'https://www.prismmodelchecker.org/papers/fmsd06.pdf'},
  {id: 'schroer-2023', label: 'Schröer et al. 2023', title: 'A Deductive Verification Infrastructure for Probabilistic Programs', url: 'https://arxiv.org/abs/2309.07781'},
  {id: 'schroer-cav-2026', label: 'Schröer et al. 2026', title: 'Caesar: A Deductive Verifier for Probabilistic Programs', url: 'https://doi.org/10.1007/978-3-032-32537-2_27'},
  {id: 'schroer-2026', label: 'Schröer and Katoen 2026', title: 'Highly Incremental: A Simple Programmatic Approach for Many Objectives', url: 'https://arxiv.org/abs/2603.02405'},
  {id: 'batz-2025', label: 'Batz et al. 2025', title: 'Foundations for Deductive Verification of Continuous Probabilistic Programs: From Lebesgue to Riemann and Back', url: 'https://doi.org/10.1145/3720429'},
  {id: 'morris-1978', label: 'Morris 1978', title: 'Counting Large Numbers of Events in Small Registers', url: 'https://doi.org/10.1145/359619.359627'},
  {id: 'vitter-1985', label: 'Vitter 1985', title: 'Random Sampling with a Reservoir', url: 'https://doi.org/10.1145/3147.3165'},
  {id: 'lumbroso-2013', label: 'Lumbroso 2013', title: 'Optimal Discrete Uniform Generation from Coin Flips, and Applications', url: 'https://arxiv.org/abs/1304.1916'},
  {id: 'batz-2021', label: 'Batz et al. 2021', title: 'Latticed k-Induction with an Application to Probabilistic Programs', url: 'https://arxiv.org/abs/2105.14100'},
  {id: 'majumdar-2025', label: 'Majumdar and Sathiyanarayana 2025', title: 'Sound and Complete Proof Rules for Probabilistic Termination', url: 'https://doi.org/10.1145/3704899'},
  {id: 'mciver-2018', label: 'McIver et al. 2018', title: 'A New Proof Rule for Almost-Sure Termination', url: 'https://arxiv.org/abs/1711.03588'},
  {id: 'hurd-2004', label: 'Hurd et al. 2004', title: 'Probabilistic Guarded Commands Mechanized in HOL', url: 'https://doi.org/10.1016/j.entcs.2004.01.021'},
  {id: 'hark-2020', label: 'Hark et al. 2020', title: 'Aiming Low Is Harder: Induction for Lower Bounds in Probabilistic Program Verification', url: 'https://arxiv.org/abs/1904.01117'},
  {id: 'paz-2014', label: 'Paz and Yechiali 2014', title: 'An M/M/1 Queue in Random Environment with Disasters', url: 'https://doi.org/10.1142/S021759591450016X'},
  {id: 'olmedo-2018', label: 'Olmedo et al. 2018', title: 'Conditioning in Probabilistic Programming', url: 'https://doi.org/10.1145/3156018'},
  {id: 'van-jaarsveld-2025', label: 'van Jaarsveld 2025', title: 'Practical Probabilistic Program Verification using Caesar', url: 'https://purl.utwente.nl/essays/106318'},
];

function variant(id, label, sourcePath, techniques, args = [], outcome = 'proof', topics = []) {
  return {id, label, sourcePath, techniques, args, outcome, topics};
}

const computation = ['--function-encoding', 'fuel-param-computation'];
const fuel = ['--function-encoding', 'fuel-param'];
const eMatching = ['--quantifier-instantiation', 'e-matching'];

// Proof-rule examples are available in the editor without adding gallery cards.
export const ruleExamples = [
  {
    id: 'classical-loop-variant',
    docSection: 'proof-rules/omega-invariants#classical-loop-variants',
    variants: [variant('countdown', 'Countdown with a loop variant', 'tests/loop-rules/omega_invariants/classical-variant.heyvl', ['omega-invariants'], ['--werr'])],
  },
  {
    id: 'symmetric-random-walk',
    docSection: 'proof-rules/ast-sublevel#usage',
    variants: [variant('square-rank', 'One-dimensional random walk', 'tests/loop-rules/ast_sublevel/random-walk-square-rank.heyvl', ['ast-sublevel'], ['--werr'])],
  },
];

// Most examples have a walkthrough or a section in the docs. Short examples can link directly to their source.
// Within each group, examples appear in this order.
export const examples = [
  {
    id: 'geometric-loop',
    group: 'random-walks',
    papers: ["batz-2021", "hark-2020"],
    category: 'probabilistic',
    title: 'Geometric Loop',
    summary:
      "How many times do we need to flip a fair coin to get heads? " +
      "Prove that the expected number of coin flips is exactly $2$, then generalize the upper bound to biased coins and different rewards.",
    topics: ['expectation', 'runtime'],
    detailSlug: 'geometric-loop',
    variants: [
      variant('invariant', 'Expected number of coin flips: upper bound by Park induction', 'tests/case-studies/geometric-loop/geometric-invariant.heyvl', ['invariants']),
      variant('k-induction', 'Expected number of coin flips: upper bound by 2-induction', 'tests/case-studies/geometric-loop/geometric-two-step.heyvl', ['k-induction']),
      variant('optional-stopping', 'Expected number of coin flips: lower bound by optional stopping', 'tests/case-studies/geometric-loop/geometric-lower-bound.heyvl', ['optional-stopping']),
      variant('omega-invariant', 'Probability of eventually seeing heads', 'tests/loop-rules/omega_invariants/first-heads.heyvl', ['omega-invariants'], ['--werr']),
      variant('refutation', 'Refuting the upper bound of 1.99 coin flips', 'tests/case-studies/geometric-loop/geometric-refutation.heyvl', ['unrolling'], ['--slice-error-first'], 'refutation'),
      variant('recursive', 'Expected number of coin flips: recursive specification', 'tests/case-studies/geometric-loop/geometric-recursive.heyvl', ['recursion']),
      variant('reward', 'Expected cost for a symbolic probability and reward per coin flip', 'tests/case-studies/geometric-loop/geometric-reward.heyvl', ['invariants'], ['--werr']),
    ],
  },
  {
    id: 'coupon-collector',
    group: 'sampling',
    papers: ['kaminski-2016', 'kaminski-2018', 'schroer-2023'],
    category: 'probabilistic',
    title: 'Coupon Collector',
    summary:
      "Draw independently from $N$ equally likely coupons until the collection is complete. " +
      "Caesar bounds the expected number of draws by $N \\cdot H_N$, where $H_N$ is the $N$-th harmonic number.",
    topics: ['runtime', 'expectation', 'functions'],
    detailSlug: 'coupon-collector',
    variants: [
      variant('main', 'Expected draws: simplified sampling', 'tests/case-studies/coupon-collector.heyvl', ['invariants'], [...fuel, ...eMatching]),
      variant('uniform', 'Expected draws: explicit uniform sampling', 'tests/case-studies/coupon-collector-uniform.heyvl', ['invariants'], ['--function-encoding', 'fuel-mono', '--max-fuel', '1', ...eMatching, '--strict']),
    ],
  },
  {
    id: 'reservoir-sampling',
    group: 'sampling',
    papers: ['vitter-1985'],
    category: 'probabilistic',
    title: 'Reservoir Sampling',
    summary:
      "Keep one uniformly chosen item from a stream without storing the whole stream. " +
      "Caesar proves matching probability bounds and termination, establishing a selection probability of $1/n$ for every position.",
    topics: ['sampling', 'probability', 'termination'],
    detailSlug: 'reservoir-sampling',
    variants: [variant('main', 'Uniform selection: upper and lower bounds and termination', 'tests/case-studies/reservoir-sampling.heyvl', ['invariants', 'ast'], [], 'proof', ['ast'])],
  },
  {
    id: 'fast-dice-roller',
    group: 'sampling',
    papers: ['lumbroso-2013', 'mciver-2018'],
    category: 'probabilistic',
    title: 'Fast Dice Roller',
    summary:
      "How can we sample uniformly from $n$ outcomes using only fair coin flips? " +
      "Compare rejection sampling with Fast Dice Roller, which reuses the randomness in rejected values.",
    topics: ['sampling', 'probability', 'functions', 'termination', 'powers'],
    detailSlug: 'fast-dice-roller',
    variants: [
      variant('slow', 'Slow Dice Roller: probability bounds and expected bit cost', 'tests/case-studies/slow-dice-roller.heyvl', ['invariants', 'ast'], ['--timeout', '30', '--function-encoding', 'fuel-mono', '--max-fuel', '1', ...eMatching, '--strict', '--werr'], 'proof', ['ast', 'expectation']),
      variant('power-of-two', 'Binary sampler: matching probability bounds and termination', 'tests/case-studies/power-of-two-sampling.heyvl', ['invariants', 'ast'], ['--timeout', '20', '--werr'], 'proof', ['ast']),
      variant('main', 'Arbitrary ranges: matching probability bounds and termination', 'tests/case-studies/fast-dice-roller.heyvl', ['invariants', 'ast'], ['--timeout', '30', '--max-fuel', '4', ...eMatching, '--werr'], 'proof', ['ast']),
    ],
  },
  {
    id: 'probability-generating-functions',
    group: 'sampling',
    papers: ['klinkenberg-2025'],
    category: 'probabilistic',
    title: 'Probability Generating Functions',
    summary:
      "How likely is a random tree to have exactly three nodes? " +
      "Use a probability generating function (PGF) to verify the distribution of all tree sizes.",
    topics: ['sampling', 'trees', 'powers', 'ast'],
    detailSlug: 'probability-generating-functions',
    variants: [variant('main', 'Catalan distribution of tree sizes', 'tests/case-studies/tree-size-pgf.heyvl', ['invariants', 'ast'], ['--werr'])],
  },
  {
    id: 'morris-counting',
    group: 'sampling',
    papers: ['morris-1978'],
    category: 'probabilistic',
    title: 'Morris Approximate Counting',
    summary:
      "A counter $c$ increments with probability $2^{-c}$ on each event. " +
      "Caesar verifies that after $n$ events the expected value of the estimate $2^c-1$ is at most $n$.",
    topics: ['expectation', 'powers'],
    detailSlug: 'morris-counting',
    variants: [variant('main', 'Upper bound on the expected count estimate', 'tests/case-studies/morris-counting.heyvl', ['invariants'], ['--werr'])],
  },
  {
    id: 'retry-moments',
    group: 'rewards',
    papers: ['schroer-2026'],
    category: 'probabilistic',
    title: 'Retry Latency and Higher Moments',
    summary:
      "With or without a cache, a database request takes two seconds on average, including retries. " +
      "Does the cache reduce the variance in response time?",
    topics: ['runtime', 'expectation', 'moments'],
    detailSlug: 'retry-moments',
    variants: [variant('main', 'Upper bounds on mean latency and second moments', 'tests/case-studies/retry-moments.heyvl', ['invariants'])],
  },
  {
    id: 'runtime-composition',
    group: 'rewards',
    papers: ['kaminski-2016'],
    category: 'probabilistic',
    title: 'Finite Expected Runtime Does Not Compose',
    summary:
      "A randomized generator and a deterministic countdown each have finite expected runtime for every fixed input. " +
      "Their composition terminates almost surely but has infinite expected runtime.",
    topics: ['runtime', 'expectation', 'termination'],
    detailSlug: 'runtime-composition',
    variants: [variant('main', 'Finite component runtimes and arbitrary lower bounds on composed runtime', 'tests/case-studies/ert-composition.heyvl', ['invariants', 'omega-invariants'], ['--werr', '--timeout', '10'])],
  },
  {
    id: 'tortoise-hare',
    group: 'sampling',
    papers: ['batz-2025'],
    category: 'probabilistic',
    title: 'Continuous Tortoise–Hare Race',
    summary:
      "A tortoise advances one unit per round while a hare sometimes jumps a random distance. " +
      "How can we bound the expected number of rounds until the hare overtakes the tortoise when jump lengths have a continuous distribution?",
    topics: ['continuous', 'expectation'],
    detailSlug: 'tortoise-hare',
    variants: [variant('main', 'Upper bound through eight Riemann intervals', 'tests/case-studies/tortoise-hare.heyvl', ['invariants'])],
  },
  {
    id: 'conditioning',
    group: 'sampling',
    papers: ['paz-2014', 'olmedo-2018'],
    category: 'probabilistic',
    title: 'Conditioning on Queue Completion',
    summary:
      "A queue receives new jobs while a server processes existing ones and may fail. " +
      "Conditioned on emptying before failure, Caesar bounds the expected number of rounds by $5n/3$ for every initial queue size $n$, without bounding the queue's growth.",
    topics: ['conditioning', 'expectation', 'probability', 'termination', 'powers'],
    detailSlug: 'conditioning',
    variants: [variant('main', 'Conditional expected rounds and observation probability', 'tests/case-studies/conditioning.heyvl', ['invariants'], ['--werr'])],
  },
  {
    id: 'die-sampling',
    group: 'sampling',
    papers: ['schroer-2023'],
    category: 'probabilistic',
    title: 'Die Sampling with Conditioning',
    summary:
      "Simulate a six-sided die with three fair coin flips by discarding outcomes seven and eight. " +
      "The bounds verified by Caesar imply that the conditional expected result is at most $2.625 / 0.75 = 3.5$.",
    topics: ['conditioning', 'probability', 'expectation'],
    sourceOnly: true,
    variants: [variant('main', 'Conditional expected die result', 'tests/loopfree-prob/six-sided-die.heyvl', ['loop-free'])],
  },
  {
    id: 'noisy-or',
    group: 'sampling',
    category: 'probabilistic',
    title: 'Noisy-OR Bayesian Network',
    summary:
      "The output of this Bayesian network is true if at least one of three Boolean signals is true. " +
      "Caesar verifies lower bounds on the probabilities of both output values.",
    topics: ['probability'],
    sourceOnly: true,
    variants: [variant('main', 'Output-probability bounds', 'tests/loopfree-prob/noisy_or.heyvl', ['loop-free'])],
  },
  {
    id: 'one-sided-random-walks',
    group: 'random-walks',
    papers: ['mciver-2018', 'schroer-2023'],
    category: 'probabilistic',
    title: 'One-Sided Random Walks',
    summary:
      "A counter decreases on heads and stays put on tails. " +
      "How can we prove that it reaches zero almost surely and bound the expected number of coin flips?",
    topics: ['termination', 'runtime', 'probability'],
    detailSlug: 'one-sided-random-walks',
    variants: [
      variant('ast', 'Countdown: almost-sure termination', 'tests/loop-rules/ast2018/negative_binomial.heyvl', ['ast'], [], 'proof', ['ast']),
      variant('past', 'Countdown: finite expected number of coin flips', 'tests/loop-rules/past2013/annotated.heyvl', ['past'], [], 'proof', ['ast', 'past']),
      variant('expected-cost', 'Counting up: expected number of coin flips', 'tests/loop-rules/induction/sprdwalk.heyvl', ['invariants'], [], 'proof', ['ast', 'past']),
      variant('two-step', 'One- or two-step countdown: expected number of coin flips', 'tests/loop-rules/induction/linear01.heyvl', ['invariants'], [], 'proof', ['ast', 'past']),
    ],
  },
  {
    id: 'two-sided-random-walks',
    group: 'random-walks',
    papers: ["mciver-2018"],
    category: 'probabilistic',
    title: 'Two-Sided Random Walks',
    summary:
      "A fair coin decides whether to move two steps toward a target or one step away. " +
      "Bound the expected number of coin flips, then study termination when an adversary can choose some steps.",
    topics: ['termination', 'runtime', 'probability'],
    detailSlug: 'two-sided-random-walks',
    variants: [
      variant('positive-drift', 'Positive drift: expected number of coin flips', 'tests/loop-rules/induction/rdwalk.heyvl', ['invariants']),
      variant('main', 'Almost-sure termination under adversarial choice', 'tests/loop-rules/ast2018/demonically_fair.heyvl', ['ast'], [], 'proof', ['ast']),
      variant('parity', 'Parity-dependent steps: almost-sure termination', 'tests/loop-rules/ast2018/ast-flipflop.heyvl', ['ast'], [], 'proof', ['ast']),
    ],
  },
  {
    id: 'escaping-spline',
    group: 'random-walks',
    papers: ["mciver-2018"],
    category: 'probabilistic',
    title: 'Escaping Spline',
    summary:
      "At position $x>0$, a walk jumps to zero with probability $1/(x+1)$ and otherwise moves to $x+1$. " +
      "It reaches zero almost surely, yet the expected number of steps is infinite.",
    topics: ['termination', 'probability'],
    detailSlug: 'escaping-spline',
    variants: [variant('main', 'Almost-sure termination', 'tests/loop-rules/ast2018/escaping_spline.heyvl', ['ast'], [], 'proof', ['ast'])],
  },
  {
    id: 'planar-random-walk',
    group: 'random-walks',
    papers: ['majumdar-2025'],
    category: 'probabilistic',
    title: 'Planar Random Walk',
    summary:
      "A walker moves north, south, east, or west with equal probability. " +
      "Why does the walk reach the origin almost surely even though the expected Manhattan distance can increase?",
    topics: ['termination', 'ast', 'axioms', 'functions'],
    detailSlug: 'planar-random-walk',
    variants: [variant('ast-sublevel', 'Planar random walk', 'tests/loop-rules/ast_sublevel/planar-walk.heyvl', ['ast-sublevel'], [...eMatching, '--timeout', '10'])],
  },
  {
    id: 'zeroconf',
    group: 'protocols',
    papers: ['bohnenkamp-2003', 'kwiatkowska-2006', 'schroer-2023'],
    category: 'probabilistic',
    title: 'Zeroconf Address Allocation',
    summary:
      "Lost probes or replies can leave an address conflict undetected. " +
      "Given a limit on the number of probes, Caesar verifies an upper bound on the probability that the address is free or the conflict is detected.",
    topics: ['protocols', 'probability', 'axioms', 'functions', 'powers'],
    detailSlug: 'zeroconf',
    variants: [variant('main', 'Upper bound on avoiding an undetected collision', 'tests/case-studies/zeroconf.heyvl', ['recursion'], eMatching)],
  },
  {
    id: 'bounded-retransmission',
    group: 'protocols',
    papers: ['helmink-1994', 'dargenio-2001', 'van-jaarsveld-2025', 'schroer-2023', 'schroer-cav-2026'],
    category: 'probabilistic',
    title: 'Bounded Retransmission Protocol',
    summary:
      "A sender retries a packet until it receives an acknowledgement or runs out of attempts. " +
      "How likely is it that every packet is acknowledged, and how many transmission attempts should we expect?",
    topics: ['protocols', 'probability', 'expectation', 'runtime', 'axioms', 'functions', 'powers'],
    detailSlug: 'bounded-retransmission',
    variants: [
      variant('combined', 'Complete message: failure probability and failed attempts', 'tests/case-studies/brp/combined.heyvl', ['invariants']),
      variant('success', 'Lower bound on success probability', 'tests/case-studies/brp/success.heyvl', ['invariants'], eMatching),
      variant('termination', 'Transmission and packet attempts: finite and geometric bounds', 'tests/case-studies/brp/termination.heyvl', ['invariants']),
      variant('failed', 'Single-packet failures and abstract packet costs', 'tests/case-studies/brp/failed.heyvl', ['invariants']),
      variant('sent', 'Expected number of sent packets', 'tests/case-studies/brp/sent.heyvl', ['invariants']),
    ],
  },
  {
    id: 'rabin-mutual-exclusion',
    group: 'protocols',
    papers: ['kushilevitz-rabin-1992', 'hurd-2004', 'schroer-2023'],
    category: 'probabilistic',
    title: 'Rabin’s Mutual-Exclusion Algorithm',
    summary:
      "Contenders repeatedly flip coins to decide whether to withdraw, aiming to leave one survivor. " +
      "For multiple contenders, Caesar proves that the probability of ending with no survivors is at most $1/3$.",
    topics: ['protocols', 'probability', 'powers'],
    detailSlug: 'rabin-mutual-exclusion',
    variants: [
      variant('nested', 'Upper bound on the probability of no survivors', 'tests/loop-rules/induction/rabin_hurd2004.heyvl', ['invariants']),
    ],
  },
  {
    id: 'selection-sort',
    group: 'data-structures',
    category: 'boolean',
    title: 'Selection Sort',
    summary:
      "Sort an integer list by repeatedly selecting the smallest remaining element. " +
      "Caesar uses Boolean loop invariants to prove that the result is nondecreasing and has the original length on termination.",
    topics: ['lists'],
    detailSlug: 'selection-sort',
    variants: [variant('main', 'Sortedness and length through loop invariants', 'tests/boolean/algorithms/selection_sort.heyvl', ['invariants'])],
  },
  {
    id: 'binary-search-trees',
    group: 'data-structures',
    papers: ['bjorner-2019'],
    category: 'boolean',
    title: 'Binary Search Trees',
    summary:
      "Look up and insert values, and find the minimum and maximum in a binary search tree. " +
      "Under the domain axioms, Caesar proves that queries return the specified values and insertion preserves tree ordering on termination.",
    topics: ['trees', 'axioms', 'functions'],
    detailSlug: 'binary-search-trees',
    variants: [variant('main', 'Membership, extrema, and insertion', 'tests/boolean/algorithms/binary_search_trees.heyvl', ['recursion'], ['--function-encoding', 'decreasing', ...eMatching])],
  },
  {
    id: 'lossy-list',
    group: 'data-structures',
    category: 'probabilistic',
    title: 'Lossy List Traversal',
    docSection: 'getting-started/heyvl-guide#verifying-our-first-program-lossy-list-traversal',
    summary:
      "Each read of a list node succeeds with probability $1/2$. " +
      "For a list of length $n$, Caesar verifies that the probability of reading the entire list is at least $2^{-n}$.",
    topics: ['lists', 'probability', 'axioms', 'functions', 'powers'],
    variants: [
      variant('main', 'Success probability for any list length', 'tests/loop-rules/induction/chain/lossy_list.heyvl', ['invariants'], eMatching),
      variant('upper-bound', 'Unread nodes after a successful traversal', 'tests/loop-rules/induction/chain/lossy_list_up.heyvl', ['invariants'], eMatching),
    ],
  },
];

// The Playground opens with the same program as the homepage and first example.
const firstExample = {
  id: 'geometric-runtime',
  title: 'Counting Coin Flips',
  docSection: 'getting-started/first-example',
  category: 'probabilistic',
  topics: ['runtime'],
  summary: 'The first example counts every coin flip up to and including the first heads.',
  variants: [variant('main', 'Expected runtime of the geometric loop', 'website/static/examples/geometric-runtime.heyvl', ['invariants'])],
};

export const playgroundExamples = [
  firstExample,
  ...examples,
  ...ruleExamples.map(entry => ({...entry, title: 'Proof Rules', topics: []})),
];

export function programInfo(exampleId, variant) {
  return {
    id: exampleId + '/' + variant.id,
    filename: variant.sourcePath.split('/').at(-1),
    args: variant.args,
  };
}

export function exampleUrl(example) {
  if (example.sourceOnly) {
    const path = example.variants[0].sourcePath.split('/').map(encodeURIComponent).join('/');
    return `https://github.com/moves-rwth/caesar/blob/main/${path}`;
  }
  return example.docSection ? `/docs/${example.docSection}` : `/docs/getting-started/zoo/${example.detailSlug}`;
}

export function getExample(id) {
  const example = examples.find((entry) => entry.id === id);
  if (!example) throw new Error(`Unknown example: ${id}`);
  return example;
}

export function getSourceVariant(exampleId, variantId) {
  const example = playgroundExamples.find((entry) => entry.id === exampleId);
  if (!example) throw new Error(`Unknown example: ${exampleId}`);
  const variant = example.variants.find((candidate) => candidate.id === variantId);
  if (!variant) throw new Error(`Unknown variant ${variantId} for example ${exampleId}`);
  return variant;
}
