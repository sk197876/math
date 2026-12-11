(** Giusti (2003), Theorem 10.5, p. 354. On the cutoff plateau,
    the trace-preserving cluster point represents the tangential
    derivative, for a value coordinate or a gradient coordinate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP Distributions SmoothCompactSet SmoothTestEvaluation
  ModuleQuotient SubspaceCarrier MeasureUP MeasureRestriction TotalScalarLpUP TotalScalarPairingValue
  TotalScalarCutoff LpConjugatePair ConjugateExponents.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevQuotientIntegration
  SobolevCompactTestLp SobolevLocalDifferenceQuotients MollificationLpRestriction.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient SquareIntegrableFields FiniteHilbertProduct.
From Giusti2003 Require Import BoundaryLocalTracePairing BoundaryTraceWeakPartial.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryTangentialComponentIdentification.
Variables (R : realType) (m : nat) (J : finType).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation E := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variables (A U : set E).
Hypotheses (hAM : measure_measurable Leb A) (hUM : measure_measurable Leb U) (hUA : U `<=` A)
  (hU : forall x, U x -> norm_domain_interior NX U x).
Local Notation mu := (measure_restrict Leb A).
Local Notation hm := (measure_restrict_is_measure hLeb A).
Local Notation nu := (measure_restrict Leb U).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation hS := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation e := (@coordinate_basis R m).
Local Notation L rho := (total_scalar_lp rho (2:R)%:E).
Local Notation F := (GRing.Lmodule.clone R (E -> R^o) _).
Local Notation S := (@giusti_ltwo_subspace R E mu hm).
Local Notation V := (subspace_space S).
Local Notation valF := (@subspace_val R F S).
Local Notation Z := (@giusti_ltwo_null_subspace R E mu hm).
Local Notation Q := (@module_quotient R V Z).
Local Notation pf := (@giusti_ltwo_field_projection R E J mu hm).
Local Notation Bq := (@giusti_ltwo_quotient_pairing R E mu hm).
Local Notation B := (@giusti_product_pairing R Q J Bq).
Local Notation delta := (@gt_7_24_difference_quotient R m).

Theorem giusti_10_5_tangential_component_of_joint_cluster (f : X -> R) (mass : R) (j : J) (i : 'I_m)
    (seqF : nat -> {ffun J -> V}) (w : {ffun J -> V}) (steps : nat -> R) :
  0 <= mass -> nu setT=mass%:E -> L nu f ->
  (forall (j0 : nat) (tests : seq {ffun J -> Q}) (epsilon : R), 0 < epsilon ->
    exists j, (j0 <= j)%N /\ forall y, y \in tests -> `|B y (pf (seqF j))-B y (pf w)| < epsilon) ->
  (forall eps : R, 0 < eps -> exists n0, forall k, (n0 <= k)%N -> 0 < `|steps k| < eps) ->
  (forall C : smooth_compact_set GX U, exists k0, forall k, (k0 <= k)%N ->
    forall x, smooth_compact_carrier C x ->
      valF (seqF k j) x = delta (e i) (steps k) (total_scalar_cutoff U f) x) ->
  has_weak_derivative hU (gt_one_coordinate_multiindex i) f (valF (w j)).
Proof.
move=> hMass0 hMass hf hCluster hSteps hMatch.
have hUM0 := @measure_restrict_measurable R E Leb A U hUM.
have eNu : measure_restrict mu U=nu.
  apply: funext=> S0; rewrite /measure_restrict.
  congr (Leb _); apply/seteqP; split=> x.
  - by move=> [_ h].
  by move=> hu; split=> //; exact: hUA hu.1.
have hp : (1:R) <= 2 by rewrite ler1n.
have local (z : V) : L nu (valF z).
  have h := @subspace_valP R F S z.
  have hL := (@gt_7_2_restriction_lp_bound R E mu hm 2 hp U hUM0 (valF z) h).1.
  by rewrite eNu in hL.
have hPair : is_lp_conjugate_pair (2:R)%:E (2:R)%:E.
  left; exists 2; split; first by rewrite ltr1n.
  split=> //.
  have e2 : (2:R)-1 = 1 by ring.
  by rewrite /finite_conjugate_exponent e2 divr1.
have h2 : (1:R) < 2 by rewrite ltr1n.
have hLimit := @gt_7_24_local_difference_quotient_pairing_limit R m U hU hUM 2 2 hPair
  mass f i steps (fun k => valF (seqF k j)) h2 hMass0 hMass hf (fun k => local (seqF k j)) hSteps hMatch.
apply: (@giusti_10_5_weak_partial_of_paired_cluster R m U hU hUM 2 2 hPair mass f (valF (w j)) i
  (fun k => valF (seqF k j)) h2 hMass0 hMass hf (local (w j)) hLimit)=> theta j0 epsilon he.
have hTest := @gt_7_24_smooth_test_global_lp R m U hU theta 2 hp.
have ht := (@gt_7_2_restriction_lp_bound R E Leb hLeb 2 hp A hAM _ hTest).1.
have ho x (hx : ~ U x) : tv theta x=0 := @smooth_test_value_outside R X R^o NX NS GX GS U _ _ hS theta x hx.
have h := @giusti_10_5_local_cluster_coordinate_pairing R E mu hm U hUM0 J seqF w j (tv theta) hCluster ht ho j0 epsilon he.
by rewrite eNu in h.
Qed.
End BoundaryTangentialComponentIdentification.
