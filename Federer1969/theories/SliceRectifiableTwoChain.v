(** Federer (1969), 4.3.8 (2), p. 444: the first four lines of the
    computation in the proof of (2),
      int_E <H^m ^ xi, F, y>(psi) dL^n y = [(H^m ^ xi) restricted
        F^# (E x Omega)](psi)
      = int_(f^-1(E)) <xi(x) restricted <Y_1 ^ ... ^ Y_n, /\^n ap
        Df(x)>, psi(x)> dH^m x
      = int_(f^-1(E)) <zeta(x), psi(x)> ap J_n f(x) dH^m x,
    for a bounded real Baire function Phi on R^n in place of the
    characteristic function of the Borel set E (Federer's E x Omega is
    the form 1_E Omega = Phi ^ Omega with Phi = 1_E).

    The first equality is 4.3.2 (1) (federer_4_3_2_1), the second is
    4.3.8 (1) (federer_4_3_8_1) with phi = Phi ^ Omega, the third is
    the H^m almost everywhere identity of SliceRectifiableTwoAlmost.v.
    Here m = k + n; H^m ^ xi is the current T with
    is_current_rectifiable_source xi T, flat by 4.1.30 (as in 4.3.8a).
    Phi(f(x)) is written Phi(F x): zeta(x) = 0 outside W, so the
    integrand vanishes off W = dmn f. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  HausdorffMeasure MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP ExteriorGrading AlternatingForms AlternatingPairing
  SmoothCompactSet SmoothTestSpaces LipschitzUP NormDifferentialUP
  CurrentSpaces FlatCurrentsUP EuclideanDistributionMeasureContext
  EuclideanLebesgueDimensions MapSliceTopAction MapSliceDefinition
  MapSliceCurrent MapSliceBallForm SummableRealFunctionUP
  CurrentRectifiableFieldUP CurrentRectifiableSourceUP
  CurrentRectifiableSimpleDensityFlat SliceRectifiableContractionTest
  SlicePropertiesIntegral SliceRectifiableContractionBaire
  SliceRectifiableZeta SliceRectifiableTwoAlmost.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceRectifiableTwoChain.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Local Notation Hm:=(@hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R N)) (k+n)).
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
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
Local Notation J:=(slice_rectifiable_jacobian xi F).
Local Notation zeta:=(slice_rectifiable_zeta h2 xi F).

(** Source for [slice_rectifiable_two_jacobian_integral]: "int_E <H^m
    ^ xi, F, y>(psi) dL^n y = [(H^m ^ xi) restricted F^# (E x
    Omega)](psi) = int_(f^-1(E)) <xi(x) restricted <Y_1 ^ ... ^ Y_n,
    /\^n ap Df(x)>, psi(x)> dH^m x = int_(f^-1(E)) <zeta(x), psi(x)>
    ap J_n f(x) dH^m x", Federer 4.3.8 (2), p. 444, lines 1-4 of the
    computation, with a bounded Baire function Phi in place of 1_E.
    Supporting lemma: both integrals exist and have the common value
    [(H^m ^ xi) restricted F^# (Phi ^ Omega)](psi). *)
Lemma slice_rectifiable_two_jacobian_integral (Phi:Y->R) (psi:DT k):
  is_slice_bounded_baire_function Phi->
  exists a:R,
    is_measure_integral Leb (real_total_integrand (fun y=>
      Phi y*value k (slice y) psi)) a%:E /\
    is_measure_integral Hm (real_total_integrand (fun x=>
      Phi (F x)*(J x*pairing (zeta x) (tX k psi x)))) a%:E.
Proof.
move=>hPhi.
have hm:=@hausdorff_measure_is_measure R
  (inner_metric_space (@euclidean_inner_productP R N)) (k+n).
have h1:=federer_4_3_8_1 hXi hT hF
  (slice_scalar_volume_form_baire h2 hPhi) psi.
eexists;split;first exact:(federer_4_3_2_1 hF hTF psi hPhi).
apply:(slice_real_total_almost_integral hm _ h1).
apply:(measure_almost_everywhere_mono hm _
  (slice_rectifiable_two_integrand_almost hU hXi hF))=>x hx.
exact:hx.
Qed.

End SliceRectifiableTwoChain.
