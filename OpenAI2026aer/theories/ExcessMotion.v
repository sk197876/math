(** OpenAI (2026), Section 5.4. Motion of the majority list in logarithmic time. *)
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
From mathcomp Require Import normedtype.
From Federer Require Import RealMetricBackground.
From OpenAI2026aer Require Import ExcessConcentric ExcessFree.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessMotion.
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
Local Notation line := (real_line_metric R).
Local Notation hZ := (@euclidean_inner_productP R j).
Local Notation Z := (inner_metric_space hZ).
Local Notation good := (@aer_excess_concentric R n m U V p D j q g nu h H delta Y psi x).
Variables (l : R) (a : R -> listQ).
Local Notation items := (fun t => [set z : Z | exists i, z = l^-1 *: a t i]).

(** Source for [aer_excess_scaled_match]: blueprint ex:barrier.
    The estimate is made in the original coordinates and
    then divided by the fixed physical scale. *)
Lemma aer_excess_scaled_match t u e d :
  0 < l -> aer_matches (a t) (a u) e -> e <= l*d ->
  forall z, items t z -> exists y, items u y /\ mdist z y <= d.
Proof.
move=> lp [sigma close] price _ [i ->].
exists (l^-1 *: a u (sigma i)); split; first by exists (sigma i).
rewrite inner_metric_distanceE -scalerBr inner_normZ normfV (gtr0_norm lp)
  mulrC ler_pdivrMr // [d* l]mulrC.
exact (le_trans (close i) price).
Qed.

Variables (r R0 e : line -> line) (path : set R) (b c k : R).
Hypotheses (lp : 0 < l) (cn : 0 <= c) (big : 3*c <= k) (one : 1 <= b)
  (rp : forall t, path t -> 0 < r t) (ip : forall t, path t -> 0 < R0 t)
  (cr : forall t, path t -> {for t, continuous r})
  (ci : forall t, path t -> {for t, continuous R0})
  (cfg : forall t, path t -> good (r t) (a t) (e t))
  (cost : forall t, path t -> e t <= l*(c*R0 t)).
Local Notation tol := (fun t => b*k*R0 t).

(** Source for [aer_excess_motion]: blueprint ex:barrier.
    No continuity of the selection of entries is used.
    It suffices to keep the two radii comparable. *)
Theorem aer_excess_motion t : path t ->
    exists d, 0 < d /\ forall u, path u -> `|u-t| < d ->
    (forall y, items t y -> exists z, items u z /\ mdist y z <= tol t) /\
    (forall z, items u z -> exists y, items t y /\ mdist z y <= tol t).
Proof.
move=> it; have rt := @rp _ it; have mt := @ip _ it.
have [r1 [p1 hi]] := @aer_excess_near R r t (2*r t) (@cr _ it) (ltac:(by lra)).
have cm : {for t, continuous (fun y : line => (-r y : line))} by exact (cvgN (@cr _ it)).
have neg : -r t < -(r t/2) by lra.
have [r2 [p2 low]] := @aer_excess_near R (fun y : line => (-r y : line)) t (-(r t/2)) cm neg.
have [r3 [p3 cap]] := @aer_excess_near R R0 t (2*R0 t) (@ci _ it) (ltac:(by lra)).
exists (Num.min r1 (Num.min r2 r3)); split; first by rewrite !lt_min p1 p2 p3.
move=> u iu; rewrite !lt_min=> /andP[d1 /andP[d2 d3]].
have rel : r u/2 <= r t <= 2*r u.
  by have w1 := hi u d1; have w2 := low u d2; apply/andP; split; lra.
have step := @aer_excess_concentric_match R n m U V p D j q g nu mm
  h H delta Y psi hn dp small x (r t) (r u) (a t) (a u) (e t) (e u)
  rt rel (@cfg _ it) (@cfg _ iu).
have paid : e t+e u <= l*(tol t).
  apply: (le_trans (lerD (@cost _ it) (@cost _ iu))).
  rewrite -mulrDr (ler_pM2l lp).
  have part := ler_wpM2l cn (ltW (cap _ d3)).
  have kn := le_trans (mulr_ge0 (ler0n R 3) cn) big.
  apply: (le_trans _ (ler_wpM2r (ltW mt) (le_trans big (ler_peMl kn one)))).
  rewrite [c*(2*R0 t)]mulrCA in part.
  by rewrite -[3*c*R0 t]mulrA; lra.
split; [exact (aer_excess_scaled_match lp step paid)|
        exact (aer_excess_scaled_match lp (aer_matches_sym step) paid)].
Qed.
End ExcessMotion.
