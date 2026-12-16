(** OpenAI (2026), Proposition 4.3. Comparison with the list
    at the centre of a node. *)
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
From OpenAI2026aer Require Import NormalList SeparationOverlap SeparationChain ConfigurationRefinement.
From Federer Require Import MetricClosedBalls RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SeparationTransport SeparationAllowance SeparationMotion.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationPropagation.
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
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Y0 := [the metricType R of Y].
Local Notation ball := (@metric_closed_ball R Y0).
Local Notation exp := (@RealExponential.exponential R).
Variables (psi : Y -> X) (h H delta C b T c : R).
Local Notation A x u := (psi @` (@metric_open_ball R Y0 x u)).
Local Notation e := (@aer_separation_tolerance R C b T).
Local Notation w := (exp b*Num.sqrt (exp (-T))).
Variables (x y : Y) (r s : R).
Local Notation inside z u :=
  (ball z (4*u) `<=` (ball x (4*r) `&` ball y (8*u))).

(** Source for [aer_separation_propagation]: blueprint
    eq:ct:majority-overlap, eq:ct:majority-matching and
    eq:ct:motion-budget. Prescribe both endpoint lists.
    Only the intermediate lists need to be chosen. *)
Theorem aer_separation_propagation (u v : listQ) :
  0 <= H -> 0 < delta -> 2*H*4^+m*delta < h ->
  0 <= C -> 1 <= T -> 0 < c <= 1 ->
  2*((c/16)^-1+1)*C <= T ->
  exp (-T) <= s -> 2*s <= r -> r <= 1 -> mdist x y <= 2*r ->
  maj (A x (c*r)) u e delta -> maj (A y (c*s)) v e delta ->
  (forall z t, s <= t <= r -> inside z t ->
     [ /\ (nu (A z (c*t)) <= (H*(c*t)^+m)%:E)%E,
       (forall a, 0 < a -> 2*a <= c*t -> ((h*a^+m)%:E <= nu (A z a))%E) &
       exists a : listQ, maj (A z (c*t)) a e delta ]) ->
  aer_matches v u w.
Proof.
move=> hn dp small cn t1 span high low sr r1 near start stop cells.
have [k [z [t [size [z0 t0] [zk tk] room step]]]] :=
  @aer_separation_transport R m x y r s c T t1 span low sr r1 near.
have k0 : k != 0%N.
  apply/eqP=> eqn; rewrite eqn t0 in tk.
  have sp := lt_le_trans (real_exponential_positive (@RealExponential.laws R) _) low.
  have hi : s < 2*s by rewrite -[s in s < _]mul1r ltr_pM2r ?ltr1n.
  rewrite tk in sr; by move: hi; rewrite ltNge sr.
have info i := @cells (z i) (t i) (room i).1 (room i).2.
have every i : exists a : listQ, maj (A (z i) (c*t i)) a e delta.
  by have [_ _ pick] := info i.
have [a allcfg] := choice every.
pose f (i : nat) := if i == 0%N then u else if i == k then v else a i.
pose d (i : nat) := c*t i.+1/2.
have cfg i (_ : (i <= k)%N) :
    (nu (A (z i) (c*t i)) <= (H*(c*t i)^+m)%:E)%E /\
    maj (A (z i) (c*t i)) (f i) e delta.
  have [ub _ _] := info i; split=> //.
  rewrite /f; case: ifP=> [/eqP ->|_]; first by rewrite z0 t0.
  case: ifP=> [/eqP ->|_]; first by rewrite zk tk.
  exact (allcfg i).
have both i (_ : (i < k)%N) :
    [ /\ 0 < d i, 2*d i <= c*t i <= 4*d i,
      2*d i <= c*t i.+1 <= 4*d i, mdist (z i) (z i.+1) <= d i &
      ((h*(d i)^+m)%:E <= nu (A (z i) (d i)))%E ].
  have [rp left right dist] := step i.
  have [_ lo _] := info i; split=> //.
  exact (lo _ rp (andP left).1).
have chain := @aer_majority_chain R n m U V p D j q g nu mm h H delta Y0 psi
  hn dp small z d (fun i => c*t i) (fun _ => e) f k cfg both.
rewrite /f eqxx (negPf k0) eqxx in chain.
exact (aer_matches_mono (aer_matches_sym chain)
  (@aer_separation_tolerance_sum R C b T (c/16) k cn
    (divr_gt0 (andP span).1 (ltr0n R 16)) t1 high size)).
Qed.
End SeparationPropagation.
