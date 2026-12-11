(** Federer (1969), 4.1.31, p. 391:
    localize an original orientation current
    to an actual compact Hausdorff-density
    current before using 4.1.30.
    The given compact source locus
    remains inside one open agreement
    neighbourhood. No global mass is required. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric InnerOwnNormTopology HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct ExteriorGrading
  CurrentCoefficientNorms CurrentSpaces CurrentSupportGeometry
  SmoothCompactSet SmoothCompactExhaustionUP SmoothCompactExhaustionSealed
  EuclideanSubmanifoldUP SubmanifoldOrientationUP SubmanifoldOrientationBasic
  SubmanifoldOrientationExtension SubmanifoldOrientationCompactField
  SubmanifoldOrientationCurrentUP SubmanifoldOrientationAmbientAction
  CurrentRectifiableFieldUP CurrentRectifiableFieldLocus CurrentRectifiableSourceUP
  CurrentRectifiableSourceExistence CurrentRectifiableSimpleDensityFlat
  CurrentRectifiableSourceLocalAgreement FlatCurrentsUP HausdorffMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CompactOrientationModel.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Vectors := (exterior_power X m).
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Variables U B : set X.
Hypothesis hU : forall x,U x->norm_domain_interior NX U x.
Variable zeta : set_type (B : set XT) -> VT.
Hypothesis hBU : B `<=` U.
Hypothesis hB : @is_euclidean_submanifold R n m 1 B.
Hypothesis hFinite : forall K : set XT,compact K->K `<=` U->
  (@hausdorff_measure R XT m (B `&` K)< +oo)%E.
Hypothesis hZeta : @is_submanifold_orienting_field R h2 n m B zeta.
Variable T : @current_space R h2 n U hU m.
Hypothesis hAction : @is_submanifold_orientation_current R h2 n m U hU B zeta T.

(** Source for [submanifold_orientation_compact_model]:
    the compact localization used in
    the diffeomorphism identity of 4.1.31,
    p. 391. The actual model
    is flat and has the
    exact unit orientation field on
    B intersect its compact carrier.
    Every original test in the
    given agreement neighbourhood is retained. *)
Theorem submanifold_orientation_compact_model (J : smooth_compact_set hNX U) :
  exists K : smooth_compact_set hNX U,
  exists xi : X -> Vectors,
  exists S : @current_space R h2 n U hU m,
  exists W : set X,
    @is_current_rectifiable_field R h2 n m U K xi /\
    @is_current_rectifiable_source R h2 n m U hU xi S /\
    @is_flat_current R h2 n m U hU S /\
    current_rectifiable_field_locus xi=B `&` smooth_compact_carrier K /\
    (forall b,smooth_compact_carrier K (set_val b)->xi (set_val b)=zeta b) /\
    @open XT W /\ smooth_compact_carrier J `<=` W /\
    W `<=` smooth_compact_carrier K /\
    forall phi : @current_test_space R h2 n U hU m,
      @current_test_support R h2 n m U hU phi `<=` W ->
      @current_value R h2 n U hU m T phi=@current_value R h2 n U hU m S phi.
Proof.
pose Exhaustion := @SmoothCompactExhaustion.value R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) U hU.
pose hExhaustion := @SmoothCompactExhaustion.laws R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) U hU.
have [j [W [hW [hJW hWK]]]] := smooth_compact_exhaustion_neighbourhood hExhaustion J.
pose K := Exhaustion j.
have hFin : (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m
    (B `&` smooth_compact_carrier K)< +oo)%E.
  rewrite -inner_own_norm_hausdorff.
  exact: (@hFinite _ (smooth_compact_is_compact K) (smooth_compact_in_domain K)).
have [xi [hXi [hOn [hOff _]]]] :=
  @submanifold_orientation_compact_field R h2 n m U B zeta K hB hZeta hFin.
have [S hS] := @current_rectifiable_source_exists R h2 n m U hU K xi hXi.
have hFlat := @current_rectifiable_simple_density_flat R h2 n m U hU K xi S hXi hS.
have hLocus : current_rectifiable_field_locus xi=B `&` smooth_compact_carrier K.
  apply/seteqP; split=> x hX.
  - apply: contrapT=> hNot.
    change (is_true (xi x != 0)) in hX.
    exact: (negP hX) (introT eqP (hOff x hNot)).
  - pose b : set_type (B : set XT) := exist _ x (mem_set hX.1).
    change (is_true (xi (set_val b) != 0)).
    rewrite (hOn b hX.2).
    exact: submanifold_orienting_value_nonzero hZeta b.
have [a [hAOn [hAOff _]]] :=
  @submanifold_orientation_measurable_extension R h2 n m B zeta hB hZeta.
have hAmbient := @submanifold_orientation_current_ambient_action R h2 n m U hU
  B zeta a T hB hAOn hAOff hAction.
have hFieldAgreement x : W x->a x=xi x.
  move=> hWx.
  case: (pselect (B x))=> hBx.
  - pose b : set_type (B : set XT) := exist _ x (mem_set hBx).
    exact (eq_trans (hAOn b) (esym (hOn b (@hWK x hWx)))).
  - rewrite (hAOff x hBx); symmetry.
    exact (hOff x (fun hx : (B `&` smooth_compact_carrier K) x => hBx hx.1)).
exists K,xi,S,W.
split; first exact hXi.
split; first exact hS.
split; first exact hFlat.
split; first exact hLocus.
split; first exact hOn.
split; first exact hW.
split; first exact hJW.
split; first exact hWK.
exact: (@current_rectifiable_source_local_agreement R h2 n m U W hU a xi T S
  hAmbient hS hFieldAgreement).
Qed.
End CompactOrientationModel.
