(** Federer (1969), 4.3.8 (2), p. 444:
      <H^m ^ xi, F, y> = (H^(m-n) restricted f^-1{y}) ^ zeta
    for L^n almost all y, read with 4.1.7, p. 356: for L^n almost all
    y, the slice is the current with the H^(m-n) density zeta_y
    (zeta on f^-1{y}, 0 elsewhere), i.e. it acts on every psi in
    D^(m-n)(U) by the H^(m-n) integral of <zeta_y, psi>.

    Proof details supplied.  Federer's computation gives the identity
    for each psi outside an L^n null set depending on psi
    (SliceRectifiableTwoFibreAlmost.v).  One null set serves all psi:
    T is in F_(m,L)(U) for a compact L (4.1.30 with 4.1.18), hence in
    F_(m,J)(U) for J = K u L; by 4.3.2 (4), <T, f, y> is in
    F_(m-n,J)(U), so |<T, f, y>(phi)| <= c_y F_J(phi), for L^n almost
    all y (4.1.12); D^(m-n)(U) has a countable F_J-dense subset;
    ||zeta_y|| is H^(m-n) summable for L^n almost all y
    (SliceRectifiableTwoMassFibre.v); the identity passes from the
    dense family to every psi (SliceRectifiableTwoLimit.v).  Here
    m = k + n. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology normedtype.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  HausdorffMeasure MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP ExteriorGrading AlternatingForms AlternatingPairing
  RealMetricBackground SmoothCompactSet SmoothTestSpaces LipschitzUP
  LipschitzConstantSealed OpenLocalLipschitzCompact NormDifferentialUP
  CurrentSpaces FlatCurrentsUP FlatCurrentFinite CurrentFlatNorm
  CurrentFlatDualSeminormBasic CurrentFlatCompactMonotone
  EuclideanLebesgueDimensions MapSliceDefinition MapSliceTestDense
  SlicePropertiesFlat SummableRealFunctionUP CurrentRectifiableFieldUP
  CurrentRectifiableSourceUP CurrentRectifiableSimpleDensityFlat
  SliceRectifiableZeta SliceRectifiableTwoFibre
  SliceRectifiableTwoFibreAlmost SliceRectifiableTwoMassFibre
  SliceRectifiableTwoLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceRectifiableTwoEndpoint.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Local Notation XI:=(inner_metric_space (@euclidean_inner_productP R N)).
Local Notation Hk:=(@hausdorff_measure R XI k).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable K:smooth_compact_set hNX U.
Variable xi:X->exterior_power X (k+n).
Hypothesis hXi:@is_current_rectifiable_field R h2 N (k+n) U K xi.
Variable T:@current_space R h2 N U hU (k+n).
Hypothesis hT:@is_current_rectifiable_source R h2 N (k+n) U hU xi T.
Variable F:X->Y.
Hypothesis hF:@is_locally_metric_lipschitz R XT YT U F.
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation tX d psi:=(@current_test_value R h2 N U hU d psi).
Local Notation value d:=(@current_value R h2 N U hU d).
Local Notation hTF:=(@current_rectifiable_simple_density_flat R h2 N (k+n)
  U hU K xi T hXi hT).
Local Notation slice y:=(@map_slice R h2 N n k U hU F hF T hTF y).
Local Notation ff:=(slice_rectifiable_fibre_field h2 xi F).
Local Notation FK J S:=(@current_flat_norm R h2 N k U hU J S).

(** Source for [federer_4_3_8_2]: "(2) <H^m ^ xi, F, y> = (H^(m-n)
    restricted f^-1{y}) ^ zeta for L^n almost all y", Federer 4.3.8
    (2), p. 444, with the current on the right read through 4.1.7,
    p. 356, as the action psi |-> int <zeta_y, psi> dH^(m-n) on
    D^(m-n)(U), zeta_y = zeta on F^-1{y} and 0 elsewhere.  Direct
    formalisation (proof details in the header). *)
Theorem federer_4_3_8_2:measure_almost_everywhere Leb [set y|
  @is_current_rectifiable_source R h2 N k U hU (ff y) (slice y)].
Proof.
have hL:=@euclidean_lebesgue_is_measure R n.
have[L0 hL0]:=hTF.
pose J:=smooth_compact_union K L0.
have hKJ:smooth_compact_carrier K `<=` smooth_compact_carrier J.
  by move=>x hx;rewrite /J /=;left.
have hLJ:smooth_compact_carrier L0 `<=` smooth_compact_carrier J.
  by move=>x hx;rewrite /J /=;right.
have hTJ:=@flat_current_compact_monotone R h2 N (k+n) U hU L0 J hLJ T hL0.
have hLf:=LipschitzConstant.laws
  (@norm_open_local_lipschitz_compact R X Y NX NY hNX hNY U F
    (smooth_compact_carrier J) hU hF (smooth_compact_is_compact J)
    (smooth_compact_in_domain J)).
have h4:=@federer_4_3_2_4 R h2 N n U hU F hF J _ hLf k T hTJ hTF.
have[C0 [hC0 hDense]]:=@map_slice_test_flat_dense R h2 N k U hU J.
pose P:=fun chi:DT k=>[set y|is_measure_integral Hk (real_total_integrand
  (fun x=>pairing (ff y x) (tX k chi x))) (value k (slice y) chi)%:E].
have hAll:=@measure_almost_everywhere_countable R Y (DT k) Leb hL C0 P hC0
  (fun chi _=>slice_rectifiable_two_test_fibre hXi hT hF chi).
have hM:=slice_rectifiable_two_mass_fibre hU hXi hF.
apply:(measure_almost_everywhere_mono hL _ (measure_almost_everywhere_and hL
  (measure_almost_everywhere_and hL h4 hAll) hM))=>y [[[_ hFy] hI] hMy].
have hnn:=current_flat_dual_nonnegative J (value k (slice y)).
have hfin:=flat_current_supported_finite hFy.
pose c:=fine (FK J (slice y)).
have hc:FK J (slice y)=c%:E by rewrite /c fineK// ge0_fin_numE.
have hc0:0<=c by rewrite -lee_fin -hc.
have hb:=current_flat_dual_finite_bound hc.
exact:(slice_rectifiable_two_test_limit hXi hKJ hDense hc0 hb hMy
  (fun chi hchi=>hI chi hchi)).
Qed.

End SliceRectifiableTwoEndpoint.
