(** OpenAI (2026), `5.4. Majority configurations on concentric balls. *)
From mathcomp Require Import all_boot all_fingroup all_order all_algebra finmap
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import NonnegativeSum NonnegativeSumSupport NonnegativeSumCountable.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness MetricDensities MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement.
From OpenAI2026aer Require Import DensityCount FibreEntries.

From Federer Require Import MeasureUP MeasureBasic MeasureSplit MeasureFiniteUnionBound.
From OpenAI2026aer Require Import DensityEntries ListMatching FibrePermutation ConfigurationFibre.

From Federer Require Import CoveringFamilyUP.
From OpenAI2026aer Require Import NormalList SeparationOverlap.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessConcentric.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Variable V : set L -> \bar R.
Variables (p : X -> X) (D : X -> Hom E E).
Variables (j q : nat) (g : X -> R_n R j).
Local Notation listQ := ('I_q -> R_n R j)%type.

Variable nu : set X -> \bar R.
Hypothesis mm : is_measure nu.
Local Notation maj := (aer_majority_configuration V p D g nu).
Variables (h H delta : R) (Y : metricType R) (psi : Y -> X).
Local Notation A x u := (psi @` (@metric_open_ball R Y x u)).
Hypotheses (hn : 0 <= H) (dp : 0 < delta) (small : 2*H*4^+m*delta < h).

Variable x : Y.

(** Source for [aer_excess_concentric]: blueprint eq:ex:rough-height
    and eq:ct:majority-overlap. These data are common to
    the two lists used at each time. *)
Definition aer_excess_concentric (s : R) (a : listQ) (e : R) :=
  maj (A x s) a e delta /\
  exists b, nu (A x s) = b%:E /\ h*s^+m <= b <= H*s^+m.

Local Notation good := aer_excess_concentric.

(** Source for [aer_excess_concentric_pair]: blueprint
    eq:ct:majority-overlap. Use the whole smaller ball
    as the intersection. *)
Lemma aer_excess_concentric_pair s t a b e f :
    0 < s -> s <= t <= 2*s -> good s a e -> good t b f ->
    aer_matches a b (e+f).
Proof.
move=> sp /andP[st ts] [ma [v [eqv /andP[lo hi]]]] [mb [w [eqw /andP[_ cap]]]].
apply: (aer_configuration_overlap mm ma mb).
have sub : A x s `<=` A x t.
  by move=> _ [z hz <-]; exists z=> //; exact (lt_le_trans hz st).
have inter : A x s `&` A x t = A x s by apply/seteqP; split=> z; [case|move=> hz; split; [|apply: sub]].
rewrite inter eqv eqw -!EFinM -EFinD lte_fin.
have up : t <= 4*s by lra.
have first := ler_wpM2l hn (lerXn2r m (ltW sp)
  (ltW (mulr_gt0 (ltr0n R 4) sp)) (le_trans st up)).
have second := ler_wpM2l hn (lerXn2r m (le_trans (ltW sp) st)
  (ltW (mulr_gt0 (ltr0n R 4) sp)) up).
apply: (le_lt_trans (lerD (ler_wpM2l (ltW dp) (le_trans hi first))
  (ler_wpM2l (ltW dp) (le_trans cap second)))).
apply: (lt_le_trans _ lo).
have strict : 2*H*4^+m*delta*s^+m < h*s^+m.
  by rewrite (ltr_pM2r (exprn_gt0 m sp)); exact small.
apply: (le_lt_trans _ strict).
by rewrite exprMn le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [aer_excess_concentric_match]: blueprint ex:barrier
    and eq:ct:majority-matching. *)
Lemma aer_excess_concentric_match s t a b e f :
    0 < s -> t/2 <= s <= 2*t -> good s a e -> good t b f ->
    aer_matches a b (e+f).
Proof.
move=> sp /andP[ts st] ma mb.
case: (lerP s t)=> cmp.
- apply: (aer_excess_concentric_pair sp _ ma mb).
  by apply/andP; split=> //; lra.
rewrite addrC; apply: aer_matches_sym.
apply: (aer_excess_concentric_pair _ _ mb ma); first by lra.
by rewrite (ltW cmp) st.
Qed.

(** Source for [aer_excess_concentric_chain]: blueprint
    eq:ex:rough-height. Repeatedly halve the larger
    radius. The sum of the tolerances is geometric. *)
Theorem aer_excess_concentric_chain s a e c (b : listQ) (u : R) :
    0 < s -> 1 <= u -> 0 <= c -> e <= c ->
    good s a e -> good (u*s) b (u*c) ->
    (forall z, 1 <= z <= u -> exists d, good (z*s) d (z*c)) ->
    aer_matches a b (4*(u*c)).
Proof.
move=> sp up cn ec ma mb lists.
suff chain (i : nat) z d : 1 <= z <= u -> z <= i%:R ->
    good (z*s) d (z*c) -> aer_matches a d (4*(z*c)).
  exact (chain _ u b (introT andP (conj up (lexx _)))
    (ltW (archi_boundP (le_trans ler01 up))) mb).
elim: i z d=> [|i ih] z d /andP[z1 zu] size0 cfg.
- by lra.
rewrite -natr1 in size0.
case: (lerP z 2)=> two.
- have width : s <= z*s <= 2*s.
    by rewrite (ler_peMl (ltW sp) z1) (ler_pM2r sp).
  apply: (aer_matches_mono (aer_excess_concentric_pair sp width ma cfg)).
  have := ler_peMl cn z1; lra.
have half : 1 <= z/2 <= u by apply/andP; split; lra.
have [d1 cm] := lists (z/2) half.
have step := ih (z/2) d1 half (ltac:(by lra)) cm.
have hp := mulr_gt0 (lt_le_trans ltr01 (andP half).1) sp.
have width : z/2*s <= z*s <= 2*(z/2*s).
  rewrite mulrA !(ler_pM2r sp).
  by apply/andP; split; lra.
apply: (aer_matches_mono (aer_matches_comp step
  (aer_excess_concentric_pair hp width cm cfg))).
have : 0 <= z*c := mulr_ge0 (le_trans ler01 z1) cn.
by rewrite [z/2*c]mulrAC; lra.
Qed.
End ExcessConcentric.
