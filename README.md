# Quantitative individual sufficiency and Bayes correlated equilibrium

Suppose two finite information structures $S$ and $T$ share a prior on the payoff state. Payoffs lie in $[0,1]$. A player can respond to their own signal and their own recommended action.

- $R(S,T)$ is the worst cost of reproducing a Bayes correlated equilibrium outcome from $S$ under $T$. For each finite game and source equilibrium outcome, the cost is the least possible maximum ex-ante gain from a unilateral deviation among rules that reproduce the joint state–action law exactly.
- $\delta(S,T)$ uses one coupling of the two structures. For each player, compare their posterior on the state and opponents’ original signals before and after additionally observing their target signal. Take the expected total variation, then the maximum over players, then the minimum over couplings.
- $\eta(S,T)$ minimizes the maximum individual total variation between the coupled law of $(\theta,s,t_i)$ and the source law of $(\theta,s)$ followed by a private kernel $g_i(t_i\mid s_i)$. All players share one coupling, and each private kernel is optimized separately.

Lean proves $R=\eta$ and $\delta/2\le R\le\delta$, with both constants sharp. A finite game and source equilibrium outcome attain the worst cost, and a target rule attains the fixed-outcome minimum. For three structures with the same prior, $R(S,U)\le R(S,T)+R(T,U)$. These results are available through `import QIS`.

For two or more players, `QIS.exact_polynomial_attainment` constructs an attaining game with exactly $|S_i|q^3|T_i|$ actions for player $i$. Here $q$ is the least power of two covering 2 and every source and target signal alphabet size. Each player holds one other player's affine verification seed. The proof gives an obedient source rule, a target rule with regret exactly $R$, and a private deviation with gain at least $R$ under every exact reproduction.

For two independent comparisons on the same players with factor costs $a$ and $b$, `QIS.IndependentProduct.operational_product_bounds` places the product cost between $\max(a,b)$ and $1-(1-a)(1-b)$. Appending an unchanged independent structure preserves $R$. When each factor reveals a fair bit to one player and original signals are constant, each factor costs $1/2$. The product costs $3/4$ if the same player sees both bits and $1/2$ if different players see them.

## Palomar statements

The five declarations under `QIS.Palomar` form one proposed registry entry. The statement file imports only Mathlib and defines the probability laws, payoff and deviation functions, feasible couplings and three comparison quantities. The solution imports the public `QIS` library. [Statement](Challenge.lean) · [Proofs](Solution.lean) · [Comparator configuration](comparator.json)

| Declaration | What it proves |
| --- | --- |
| `exactComparison` | A single statistical coupling with a separate private kernel for each player gives the exact worst-case cost of reproducing an obedient outcome. |
| `posteriorBounds` | $\delta/2\le R\le\delta$ for every finite nonempty player population and every normalized choice on null observations. |
| `bernoulliValues` | For one initially uninformed player learning a Bernoulli state with $0\le p\le 1/2$, $R=p$ and $\delta=2p(1-p)$. The upper constant is attained at $p=1/2$. The ratio approaches the lower constant as positive $p$ tends to zero. |
| `polynomialAttainment` | For at least two players, a game with the stated action counts attains $R$. One exact target rule keeps every deviation gain at most $R$, and every exact target rule admits a deviation gaining at least $R$. |
| `independentProduct` | The product-cost bounds apply when the source and target state–signal laws each factor across the two comparisons. Games and feasible couplings for the product can be unrestricted. |

The three comparison quantities allow heterogeneous private signals and zero-probability events. The state–action law includes the full recommended action profile. The directed triangle inequality, one-player relation to fixed-prior statistical deficiency and independent-product examples are additional results in the library.

Arthur Freitas Ramos is the author and maintainer of this formalization. The project is distributed under Apache-2.0. [Project metadata](formalization.yaml) · [License](LICENSE)

## Reproduce the checks

From the repository root, use the pinned Lean toolchain and Mathlib dependencies. The first command builds the library with warnings treated as errors. The second compiles a client that imports its public entry point. The axiom audit checks the declarations reachable from the public import. The Python commands check the 18 original and 14 independent-product LP certificates and enumerate an affine witness over fields of order two and four using exact arithmetic.

```sh
lake --wfail build
lake env lean -DwarningAsError=true scripts/Public.lean
lake env lean -DwarningAsError=true scripts/ProofIntegrity.lean
python3 -S computation/finite_lp.py --verify computation/certificates.json
python3 -S computation/affine_witness.py
python3 -S computation/product_fixtures.py --verify computation/product_certificates.json
```

To check the proposed registry declarations, build the independent Challenge and run the pinned Lean distribution's Comparator on a Linux host that supports Bubblewrap user namespaces. The five deliberate statement holes are confined to the Challenge. The proof and fixture checks above can be run separately.

```sh
lake build Challenge
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config comparator.json
```
