(** MK2, Lemma 6.11, p. 19. The zero extensions of the
    adjoint solution and its gradient satisfy the whole-space
    weak gradient identity used by Menne 7.8. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP FiniteCoordinates
  CurrentMapDifferential EllipticSystemForms MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic RestrictedAlmostEverywhere
  MeasurableFunctionUP PartialFunctionBasic MeasureIntegralUP SummableRealFunctionUP
  TotalScalarCutoff ExtendedRealOrderLimit.
From Giusti2003 Require Import BoundaryZeroExtendedField DirichletScalarZeroExtension.
From Menne2012 Require Import AdjointContractionGradient AdjointCoordinateGradient AdjointDirichletExtension.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletAdjointExtension.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation e := (@coordinate_basis R m).
Variable U : set E.
Hypothesis hUM : measure_measurable Leb U.
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Variable mass : R.
Hypotheses (hMass : 0 <= mass) (hVol : mu setT=mass%:E).
Local Notation M nu T f := (is_measure_measurable_function nu (partial_function_total (f : E -> T))).
Local Notation I nu g a := (is_measure_integral nu (real_total_integrand g) a%:E).
Local Notation d phi := (@current_map_differential R m k U phi).
Local Notation Lim z := (extended_order_limit (fun i => (z i)%:E) 0).
Local Notation cut f := (giusti_10_1_zero_field U f).

Theorem mk2_6_11_adjoint_zero_extension (u : X -> Y) (F : X -> H) a b V M0
    (phi : nat -> X -> Y) (a_j b_j : nat -> R) :
  M mu YT u -> I mu (fun x => (NY (u x))^+2) a ->
  M mu HT F -> I mu (fun x => (NH (F x))^+2) b ->
  0 <= V -> 0 <= M0 ->
  measure_almost_everywhere mu [set x | NY (u x) <= V /\ NH (F x) <= M0] ->
  (forall n, is_elliptic_system_test U (phi n)) ->
  (forall n, M mu YT (fun x => phi n x-u x) /\ I mu (fun x => (NY (phi n x-u x))^+2) (a_j n)) ->
  (forall n, M mu HT (fun x => d (phi n) x-F x) /\ I mu (fun x => (NH (d (phi n) x-F x))^+2) (b_j n)) ->
  Lim a_j -> Lim b_j ->
  M Leb YT (cut u) /\ M Leb HT (cut F) /\
  (exists a0, I Leb (fun x => NY (cut u x)) a0) /\
  (exists b0, I Leb (fun x => NH (cut F x)) b0) /\
  @menne_adjoint_has_weak_gradient R m k (cut u) (cut F) /\
  measure_almost_everywhere Leb [set x | NY (cut u x) <= V /\ NH (cut F x) <= M0].
Proof.
move=> hu ha hF hb hV hM hBound ht hErrV hErrF hLA hLB.
have [hmu hIu] := @menne_7_8_dirichlet_extension_summable_norm R E Leb hLeb U hUM
  Y _ hY u a mass hMass hVol hu ha.
have [hmF hIF] := @menne_7_8_dirichlet_extension_summable_norm R E Leb hLeb U hUM
  H _ hH F b mass hMass hVol hF hb.
split=> //; split=> //; split=> //; split=> //; split.
- apply: (@menne_7_8_weak_gradient_from_coordinates R m k (cut u) (cut F))=> i j.
  have eu : (fun x => cut u x j) = total_scalar_cutoff U (fun x => u x j).
    apply: funext=> x; case: (pselect (U x))=> hx.
    - by rewrite giusti_10_1_zero_field_on // total_scalar_cutoff_on.
    by rewrite giusti_10_1_zero_field_off // total_scalar_cutoff_off // ffunE.
  have eF : (fun x => cut F x (e i) j) = total_scalar_cutoff U (fun x => F x (e i) j).
    apply: funext=> x; case: (pselect (U x))=> hx.
    - by rewrite giusti_10_1_zero_field_on // total_scalar_cutoff_on.
    by rewrite giusti_10_1_zero_field_off // total_scalar_cutoff_off // hom_zeroE ffunE.
  rewrite eu eF.
  exact: (@giusti_10_63_dirichlet_zero_extended_coordinate_gradient R m k U hUM mass hMass hVol
    u F phi a b a_j b_j i j hu ha hF hb ht hErrV hErrF hLA hLB).
have hOn := (@restricted_almost_everywhere_iff R E Leb U _).1 hBound.
apply: (@measure_almost_everywhere_mono R E Leb hLeb _ _ _ hOn)=> x hx.
case: (pselect (U x))=> hX0.
- by change (NY (cut u x) <= V /\ NH (cut F x) <= M0); rewrite !giusti_10_1_zero_field_on //; exact: hx hX0.
by change (NY (cut u x) <= V /\ NH (cut F x) <= M0); rewrite !giusti_10_1_zero_field_off // !inner_norm0.
Qed.
End DirichletAdjointExtension.
