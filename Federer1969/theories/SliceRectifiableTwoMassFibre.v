(** Federer (1969), 4.3.8 (2), p. 444: for L^n almost all y the
    fibre current (H^(m-n) restricted f^-1{y}) ^ zeta has an H^(m-n)
    summable mass density ||zeta_y||, and |<zeta_y(x), phi(x)>| <=
    ||zeta_y(x)|| F_J(phi) for every compact J containing K.

    Proof details supplied.  By SliceRectifiableTwoMassCoarea.v the
    outer integral of the fibre integrals of ||zeta_y|| is real; hence
    these fibre integrals are finite for L^n almost all y (2.4.4), and
    for y outside the target Z the fibre is empty.  The pointwise
    bound is 1.8.1, p. 38, with ||phi(x)|| <= F_J(phi) for x in J
    (4.1.12, p. 367); zeta_y(x) != 0 only for x in W, a subset of K.
    Here m = k + n. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology normedtype.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  HausdorffMeasure MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureSummableFiniteValues MeasureDensityNullSets ExteriorGrading
  AlternatingForms AlternatingPairing PairingLinear RealMetricBackground
  SmoothCompactSet SmoothTestSpaces LipschitzUP NormDifferentialUP
  CurrentSpaces EuclideanLebesgueDimensions SummableRealFunctionUP
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension
  ParameterizedIntegral CurrentCoefficientNorms CurrentDualNorm
  RealFunctionalNormUP CurrentFlatFormSeminormLaws
  CurrentFlatTestPointBounds CurrentRectifiableFieldUP
  CurrentRectifiableFieldLocus PartialExtendedOrderLoci
  SliceRectifiableZeta SliceRectifiableTwoFibre
  SliceRectifiableTwoMassCoarea.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceRectifiableTwoMassFibre.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XI:=(inner_metric_space (@euclidean_inner_productP R N)).
Local Notation Hk:=(@hausdorff_measure R XI k).
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable K:smooth_compact_set hNX U.
Variable xi:X->exterior_power X (k+n).
Hypothesis hXi:@is_current_rectifiable_field R h2 N (k+n) U K xi.
Variable F:X->Y.
Hypothesis hF:@is_locally_metric_lipschitz R (real_norm_metric_space hNX)
  (real_norm_metric_space hNY) U F.
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation tX d psi:=(@current_test_value R h2 N U hU d psi).
Local Notation W:=(current_rectifiable_field_locus xi).
Local Notation zeta:=(slice_rectifiable_zeta h2 xi F).
Local Notation ff:=(slice_rectifiable_fibre_field h2 xi F).
Local Notation VN d:=(@current_vector_mass R h2 N d).
Local Notation Flat J:=(@current_flat_test_seminorm R h2 N k U hU J).

(** Source for [slice_rectifiable_two_fibre_vanish]: zeta_y(x) = 0
    unless x is in W and F(x) = y, Federer 4.3.8, p. 444 ("zeta(x) =
    0 for all other x").  Supporting lemma. *)
Lemma slice_rectifiable_two_fibre_vanish y x:ff y x!=0->W x/\F x=y.
Proof.
rewrite /slice_rectifiable_fibre_field;case:pselect=>hFx;last by rewrite eqxx.
by move=>hz;split=>//;case:(slice_rectifiable_zeta_nonzero_locus hz).
Qed.

(** Source for [slice_rectifiable_two_mass_fibre]: for L^n almost all
    y, ||zeta_y|| is H^(m-n) summable, i.e. the current "(H^(m-n)
    restricted f^-1{y}) ^ zeta" of Federer 4.3.8 (2), p. 444, has
    finite mass (4.1.7, p. 356; 3.2.22 (3), p. 258, with 2.4.4).
    Supporting lemma (proof detail in the header). *)
Lemma slice_rectifiable_two_mass_fibre:measure_almost_everywhere Leb
  [set y|is_measure_summable Hk (real_total_integrand (fun x=>
    VN k (ff y x)))].
Proof.
have hL:=@euclidean_lebesgue_is_measure R n.
have hk:=@hausdorff_measure_is_measure R XI k.
have[Z [hWZ [b hP]]]:=slice_rectifiable_two_mass_coarea hU hXi hF.
have hFin:=measure_summable_finite_almost hL (ex_intro _ b hP).
apply:(measure_almost_everywhere_mono hL _ hFin)=>y [t [ht hfin]].
move/partial_function_zero_extension_graph:ht=>[[hZy ht]|[hZy _]];
  last first.
  exists 0;apply:(measure_integral_graph_equivalent _
    (measure_extended_zero_integral hk))=>x s.
  rewrite real_total_integrand_graph.
  have->:ff y x=0.
    apply/eqP/negP=>/negP/slice_rectifiable_two_fibre_vanish [hWx hFx].
    by apply:hZy;apply:hWZ;exists x.
  rewrite (real_seminorm_zero (current_vector_mass_real_norm h2 N k).1).
  by split=><-.
move/(parameterized_integral_specification _ _ y t):ht.
by rewrite -(fineK hfin)=>ht;exists (fine t).
Qed.

(** Source for [slice_rectifiable_two_fibre_test_bound]: |<zeta_y(x),
    phi(x)>| <= ||zeta_y(x)|| F_J(phi), Federer 1.8.1, p. 38, and
    4.1.12, p. 367, for a compact J containing K, as used in 4.3.8
    (2), p. 444.  Supporting lemma (proof detail in the header). *)
Lemma slice_rectifiable_two_fibre_test_bound (J:smooth_compact_set hNX U)
    y x (phi:DT k):
  smooth_compact_carrier K `<=` smooth_compact_carrier J->
  `|pairing (ff y x) (tX k phi x)|<=VN k (ff y x)*Flat J phi.
Proof.
move=>hKJ.
have hF0:=real_seminorm_nonnegative
  (@current_flat_test_is_seminorm R h2 N k U hU J) phi.
have hV0:=real_seminorm_nonnegative
  (@current_vector_mass_real_norm R h2 N k).1 (ff y x).
case:(eqVneq (ff y x) 0)=>[h0|hz].
  by move:hV0;rewrite h0 -pairing_leftE linear0 normr0=>hV0;rewrite mulr_ge0.
have[hWx _]:=slice_rectifiable_two_fibre_vanish hz.
have hKx:=@current_rectifiable_locus_in_compact R h2 N (k+n) U K xi hXi x hWx.
have hB:=real_functional_norm_bound
  (@current_mass_pairing_norm R h2 N k (ff y x)) (tX k phi x).
rewrite pairing_rightE in hB;apply:(le_trans hB);apply:ler_wpM2l=>//.
exact:current_flat_test_point_bound (hKJ _ hKx).
Qed.

End SliceRectifiableTwoMassFibre.
