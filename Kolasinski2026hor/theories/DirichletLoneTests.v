(** MK2, Lemma 6.11, p. 19. Pass the original zero-trace
    unknown to the compact tests in the mixed-energy equation,
    and bound each adjoint test by the original negative norm. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP Distributions
  CurrentMapDifferential EllipticSystemForms MeasureUP MeasureRestriction MeasureAlmostUP
  MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalLoneSummability TotalScalarPairing FunctionLatticeSeminormUP
  MeasureIntegralUP SummableRealFunctionUP SymmetricForms MeasureEssentialNorm TotalEssentialNormBound
  RegularityStatement SmoothTestEvaluation SmoothTestSpaces.
From MK2 Require Import VectorSobolevTrace NegativeNorms EllipticOperators.
From MK2 Require Import DirichletSignedWeakEquation DirichletLaplaceTransfer.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletLoneTests.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set E.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation DT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation DD := (@distribution_space R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation valD := (@distribution_value R X Y NX NY GX GY U hU).
Local Notation D phi := (@current_map_differential R m k U phi).
Local Notation L := (total_scalar_lp mu 1%:E).
Local Notation N := (finite_total_scalar_lp_norm mu 1%:E).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).

Lemma mk2_6_11_nonnegative_lone_integral (g : E -> R) :
  L g -> (forall x, 0 <= g x) -> I g (N g).
Proof.
move=> hg h0.
have h := @total_scalar_lone_absolute_integral R E mu hm g hg.
have e : (fun x => `|g x|)=g by apply: funext=> x; rewrite ger0_norm.
by rewrite e in h.
Qed.

Theorem mk2_6_11_lone_compact_test_approximation (u : X -> Y) (F : X -> H) :
  @mk2_6_16_vector_w1p_zero_trace R m k U hU 1 u F ->
  forall eps : R, 0 < eps -> exists (phi : X -> Y) a b,
    is_elliptic_system_test U phi /\
    I (fun x => NY (phi x-u x)) a /\ I (fun x => NH (D phi x-F x)) b /\ a < eps /\ b < eps.
Proof.
move=> [_ hApprox] eps he.
have [theta [_ [_ [hV [hF hE]]]]] := hApprox eps he.
pose a := N (fun x => NY (tv theta x-u x)).
pose b := N (fun x => NH (D (tv theta) x-F x)).
have hA : 0 <= a := @function_seminorm_nonnegative R E L N (@finite_total_scalar_lp_norm_laws R E mu hm 1%:E) _ hV.
have hB : 0 <= b := @function_seminorm_nonnegative R E L N (@finite_total_scalar_lp_norm_laws R E mu hm 1%:E) _ hF.
exists (tv theta),a,b; split; first exact: (@mk2_6_11_elliptic_system_test_of_distribution_test R m k U hU theta).
split; first exact: (@mk2_6_11_nonnegative_lone_integral _ hV (fun x => inner_norm_nonnegative hY _)).
split; first exact: (@mk2_6_11_nonnegative_lone_integral _ hF (fun x => inner_norm_nonnegative hH _)).
split.
- apply: le_lt_trans _ hE; by rewrite lerDl.
apply: le_lt_trans _ hE; by rewrite lerDr.
Qed.

Local Notation DS := (@distribution_smooth_space R X Y NX NY GX GY U hU).
Local Notation ev := (@distribution_smooth_value R X Y NX NY GX GY U hU).
Local Notation hS := (@distribution_smooth_laws R X Y NX NY GX GY U hU).
Local Notation diff := (@distribution_smooth_derivatives R X Y NX NY GX GY U hU).
Local Notation Ntest := (@mk2_6_6_test_norm R m k U hU 0 +oo).
Local Notation Neg := (@mk2_6_6_negative_norm R m k U hU 0 +oo).

Theorem mk2_6_11_adjoint_uniform_test_bound (S : DD) b (theta : DT) d :
  (Neg S <= b%:E)%E -> 0 <= d ->
  (forall x, U x -> NH (D (tv theta) x) <= d) -> `|valD S theta| <= b*d.
Proof.
move=> hb hd hD.
have hq : (1 <= +oo :> \bar R)%E := leey _.
have hb0 : 0 <= b.
  rewrite -lee_fin; exact: le_trans (@mk2_6_6_negative_norm_nonnegative R m k U hU 0 +oo S hq) hb.
pose f x := @regularity_jet_length R m Y _ hY 1%N (diff 1%N x (smooth_test_inclusion hS theta)).
have hN : (Ntest theta <= d%:E)%E.
  apply: (@total_essential_norm_bound R E mu hm f d hd).
  apply: (@measure_almost_everywhere_mono R E mu hm U _ _ (@measure_restrict_almost_everywhere_set R E Leb hLeb U))=> x hx.
  change (`|f x| <= d).
  rewrite /f (@mk2_6_6_test_gradient_length R m k U hU theta x hx) (ger0_norm (inner_norm_nonnegative hH _)).
  exact: hD x hx.
have hN0 : (0 <= Ntest theta)%E := @measure_essential_norm_nonnegative R E _ mu (fun y : R => `|y|) (total_scalar_function f).
have hFin : Ntest theta \is a fin_num.
  rewrite fin_numElt; apply/andP; split.
  - exact: lt_le_trans (ltNyr (0:R)) hN0.
  exact: le_lt_trans hN (ltry d).
pose v := fine (Ntest theta).
have e : Ntest theta=v%:E := esym (fineK hFin).
have hv : 0 <= v by move: hN0; rewrite e lee_fin.
have hvd : v <= d by move: hN; rewrite e lee_fin.
apply: le_trans (@mk2_6_16_distribution_test_bound R m k U hU +oo S theta b v hq hv e hb) _.
exact: (@ler_wpM2l R b hb0 _ _ hvd).
Qed.
End DirichletLoneTests.
