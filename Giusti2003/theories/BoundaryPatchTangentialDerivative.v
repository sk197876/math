(** Giusti (2003), Theorem 10.3, p. 353, (10.11).
    A uniform integral bound on the larger boundary patch gives
    all the tangential weak gradient derivatives on the cutoff
    plateau. Compactness ensures that the translated arguments used
    in the local criterion stay inside the plateau. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanCoordinateMetric InnerProductUP InnerNorm InnerMetric HilbertFormCompactness
  RealNormUP NormMetric EuclideanLebesgueDimensions FiniteCoordinates EuclideanCompactLebesgueData
  NormDifferentialUP SmoothCompactSet CompactNormDomainRadius
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralAlmostEquality
  MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality
  AdmissibleDeformationRectifiableRestriction MeasurableFunctionUP MeasurableAlmostModification
  PartialFunctionBasic SummableRealFunctionUP TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryPrincipalEnergy.
From Giusti2003 Require Import BoundarySquareRestriction BoundaryTangentialWeakDerivative
  BoundaryTangentialGradientMoment.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PatchTangentialDerivative.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation H := (Hom X (R_n R k)).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation W := (inner_metric_space hH).
Local Notation ex := (@coordinate_basis R m).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Variables (U A : set X).
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set T)) (hUA : U `<=` A).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation nu := (measure_restrict Leb (A : set T)).
Local Notation cut C := (measure_restrict Leb (smooth_compact_carrier C : set T)).
Local Notation hc C := (measure_restrict_is_measure hm (smooth_compact_carrier C : set T)).
Local Notation I rho f a := (is_measure_integral rho (real_total_integrand f) a%:E).
Local Notation M rho f := (is_measure_measurable_function rho (partial_function_total (f : X -> W))).
Local Notation L := (total_scalar_lp mu (2:R)%:E).
Local Notation N := (finite_total_scalar_lp_norm mu (2:R)%:E).
Variables (G : X -> H) (zeta : X -> R) (Z : R -> X -> H).
Variable d : 'I_m.
Local Definition G0 (x : X) : H := if pselect (U x) then G x else 0.
Local Definition E (Q : X -> H) (h : R) :=
  @giusti_10_1_cutoff_gradient R T H zeta (fun x => h^-1*:(Q (x+h*:ex d)-Q x)) (Z h).

Section Entry.
Variables (i : 'I_m) (j : 'I_k).
Local Notation f := (fun x : X => G x (ex i) j).

Theorem giusti_10_3_tangential_component_from_patch_estimate (mass K t : R) :
  0 <= mass -> mu setT=mass%:E -> 0 <= K -> 0 < t -> L f ->
  (forall x, U x -> zeta x = 1) -> (forall h x, U x -> Z h x = 0) ->
  (forall h, 0 < h -> h < t -> M nu (E G h) /\
    exists b, I nu (fun x => (NH (E G h x))^+2) b /\ b <= K^+2) ->
  exists w : X -> R, L w /\ N w <= K /\ has_weak_derivative hU (gt_one_coordinate_multiindex d) f w.
Proof.
move=> hm0 hmU hK ht hf hZeta hZ hBig.
apply: (@giusti_10_3_tangential_component_weak_derivative R m k U hU hUM G zeta Z d i j mass K
  hm0 hmU hK hf hZeta hZ)=> C.
have hOpen x : smooth_compact_carrier C x -> norm_domain_interior NX U x.
  move=> hx; exact: (@hU x (smooth_compact_in_domain C x hx)).
have [r [hr hR]] := @norm_compact_uniform_domain_radius R X NX GX U
  (smooth_compact_carrier C) (smooth_compact_is_compact C) hOpen.
exists (Num.min r t); split; first by rewrite lt_min hr ht.
move=> h hh; rewrite lt_min=> /andP [hhr hht].
have [hE [b [hb hB]]] := hBig h hh hht.
have hCU : (smooth_compact_carrier C : set T) `<=` A.
  move=> x hx; exact: (@hUA x (smooth_compact_in_domain C x hx)).
have [hmE [a [ha hA]]] := @giusti_10_3_square_moment_restrict R T H _ hH Leb hm
  A (smooth_compact_carrier C) hCU (@euclidean_smooth_compact_lebesgue_measurable R m U C) (E G h) b hE hb.
have hAt x : smooth_compact_carrier C x -> E G h x = E G0 h x.
  move=> hx.
  have hUx := smooth_compact_in_domain C x hx.
  have hStep : NX (h*:ex d) < r.
    by rewrite inner_normZ euclidean_coordinate_unit_norm mulr1 (ger0_norm (ltW hh)).
  have hShift := hR x (h*:ex d) hx hStep.
  by rewrite /E /giusti_10_1_cutoff_gradient /G0; case: pselect=> //; case: pselect.
have hAlmost := @measure_restrict_almost_everywhere_set R T Leb hm (smooth_compact_carrier C).
have hEq : measure_almost_equal (cut C) (partial_function_total (E G h : T -> W))
    (partial_function_total (E G0 h : T -> W)).
  apply: (@measure_almost_equal_total R T W (cut C) _ _).2.
  exact: (@measure_almost_everywhere_mono R T (cut C) (hc C) _ _ hAt hAlmost).
split.
  exact: (@measurable_function_almost_equal R T W (cut C) (hc C) _ _ hmE hEq).
exists a; split; last exact: (le_trans hA hB).
apply: (@measure_integral_almost_equal R T (cut C) (hc C) _ _ _ ha).
apply: (@measure_almost_everywhere_mono R T (cut C) (hc C) _ _ _ hAlmost)=> x hx.
exists ((NH (E G h x))^+2)%:E; rewrite !real_total_integrand_graph.
by split; last rewrite (hAt x hx).
Qed.
End Entry.

Theorem giusti_10_3_tangential_gradient_from_patch_estimate (mass K t : R) :
  0 <= mass -> mu setT=mass%:E -> 0 <= K -> 0 < t ->
  (forall (i : 'I_m) (j : 'I_k), L (fun x => G x (ex i) j)) ->
  (forall x, U x -> zeta x = 1) -> (forall h x, U x -> Z h x = 0) ->
  (forall h, 0 < h -> h < t -> M nu (E G h) /\
    exists b, I nu (fun x => (NH (E G h x))^+2) b /\ b <= K^+2) ->
  exists w : ('I_m * 'I_k)%type -> X -> R,
    (forall ij, has_weak_derivative hU (gt_one_coordinate_multiindex d)
      (fun x => G x (ex ij.1) ij.2) (w ij)) /\
    exists a, I mu (fun x => \sum_(ij : ('I_m * 'I_k)%type) (w ij x)^+2) a /\
      a <= (m*k)%:R*K^+2.
Proof.
move=> hm0 hmU hK ht hL hZeta hZ hBig.
have hW (ij : ('I_m * 'I_k)%type) :=
  @giusti_10_3_tangential_component_from_patch_estimate ij.1 ij.2 mass K t
    hm0 hmU hK ht (hL ij.1 ij.2) hZeta hZ hBig.
have [w hw] := choice hW.
exists w; split; first by move=> ij; exact: (hw ij).2.2.
have [a [ha hA]] := @giusti_10_3_finite_quadratic_moment R T [the finType of ('I_m * 'I_k)%type]
  mu (measure_restrict_is_measure hm U) w K hK (fun ij => conj (hw ij).1 (hw ij).2.1).
exists a; split=> //.
by rewrite card_prod !card_ord in hA.
Qed.
End PatchTangentialDerivative.
