(** Menne (2013), first reduction in Theorem 3.4, p. 723.
    Testing the approximation correction against its own
    gradient controls its quadratic error by the omitted
    Sobolev gradient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions EuclideanRankOneInner FiniteCoordinates HomCompositionDeterminant Hom
  InnerNorm InnerMetric HilbertFormCompactness RealMetricBackground BorelFunctionUP
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  MeasureIntegralComparison MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  MeasurableFunctionUP PartialFunctionBasic SummableRealFunctionUP SummableRealArithmetic
  PartialExtendedOrderLoci RadialHolderExtensionPolar.
From Giusti2003 Require Import BoundaryDivergenceCoefficientFlux BoundaryVolumeLoad.
From Menne2013 Require Import InteriorEnergyTesting.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorDirichletStability.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm hH).
Local Notation hN := (inner_norm_real_norm hH).
Local Notation HT := (inner_metric_space hH).
Local Notation T := (inner_metric_space hX).
Local Notation RT := (real_line_metric R).
Local Notation ex := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set T.
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation Meas F := (is_measure_measurable_function mu (partial_function_total (F : T -> HT))).
Local Notation I F b := (is_measure_integral mu (real_total_integrand F) b%:E).
Local Notation Sq F := (fun x : T => (N (F x))^+2).
Local Notation op := (@symmetric_operator_norm R H R^o N hN.1 (fun t : R^o => `|t|) 2).
Variable coeff : X -> A.
Hypotheses (hB : forall v w, is_borel_function (fun x : T => (elliptic_form_value (coeff x) v w : RT)))
  (hU : forall x, U x -> (op (coeff x) <= 2%:E)%E)
  (hCoercive : forall x, U x -> forall v, (N v)^+2/2 <= elliptic_form_value (coeff x) v v).
Local Notation pair F P := (fun x => elliptic_form_value (coeff x) (F x) (P x)).
Local Notation flux F := (fun x : X => @giusti_10_42_divergence_flux R m k (coeff x) (F x)).

Theorem menne_3_4_dirichlet_correction_quadratic_stability (F E : X -> H) b c :
  Meas F -> Meas E -> I (Sq F) b -> I (Sq E) c ->
  (forall eps : R, 0 < eps -> exists (P : X -> H) s d,
    Meas (fun x => F x-P x) /\ I (Sq (fun x => F x-P x)) s /\ s < eps^+2 /\
    I (pair F P) d /\ I (pair E P) d) ->
  Num.sqrt b <= 4*Num.sqrt c.
Proof.
move=> hF hE hb hc hTests.
have hBase := @hom_rank_one_baseP R X Y m k ex
  (@coordinate_basisP R m) ey (@coordinate_basisP R k).
have hM0 : (0:R) <= 2 := ler0n R 2.
have [hFF [bf [hbF /andP[hbf0 hbf]]]] :=
  @giusti_10_42_divergence_flux_square_moment R m k U coeff F hB 2 b hM0 hU hF hb.
have [hEF [cf [hcF /andP[hcf0 hcf]]]] :=
  @giusti_10_42_divergence_flux_square_moment R m k U coeff E hB 2 c hM0 hU hE hc.
have hTests0 eps : 0 < eps -> exists (P : X -> H) s d,
    Meas (fun x => F x-P x) /\ I (Sq (fun x => F x-P x)) s /\ s < eps^+2 /\
    I (fun x => dot (flux F x) (P x)) d /\ I (fun x => dot (flux E x) (P x)) d.
  move=> he.
  have [P [s [d [hP [hs [hsE [hPF hPE]]]]]]] := hTests eps he.
  exists P,s,d; split=> //; split=> //; split=> //.
  split.
  - apply: (measure_integral_graph_equivalent _ hPF)=> x z.
    by rewrite !real_total_integrand_graph giusti_10_42_divergence_flux_pairing.
  apply: (measure_integral_graph_equivalent _ hPE)=> x z.
  by rewrite !real_total_integrand_graph giusti_10_42_divergence_flux_pairing.
have [w [hW hWE]] := @menne_3_4_test_at_quadratic_gradient_limit R T H dot hH _ _ hBase mu hm
  (flux F) (flux E) F bf cf b hFF hEF hF hbF hcF hb hTests0.
have hLeft := @real_total_integral_scale R T mu hm _ _ 2^-1 hb.
have hMaj : measure_almost_everywhere mu (partial_extended_le_locus
    (real_total_integrand (fun x => 2^-1*Sq F x)) (real_total_integrand (fun x => dot (flux F x) (F x)))).
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hLeb U))=> x hx.
  exists (2^-1*Sq F x)%:E,(dot (flux F x) (F x))%:E.
  rewrite !real_total_integrand_graph lee_fin giusti_10_42_divergence_flux_pairing.
  by split=> //; split=> //; rewrite mulrC; exact: hCoercive.
have hbW := @measure_integral_monotone R T mu hm _ _ _ _ hLeft hW hMaj.
rewrite lee_fin in hbW.
have [z [hz hBound]] := @giusti_10_1_volume_load_of_square_bound R T H dot hH _ _ hBase mu hm
  (flux E) F cf b b hEF hF hcF hb (lexx _).
have eW := EFin_inj (measure_integral_unique hz hWE).
rewrite eW in hBound.
have hbNonneg : 0 <= b.
  have h := @total_integral_nonnegative R T mu _ _ hm (fun x => sqr_ge0 (N (F x))) hb.
  by move: h; rewrite lee_fin.
have hC : 0 <= c.
  have h := @total_integral_nonnegative R T mu _ _ hm (fun x => sqr_ge0 (N (E x))) hc.
  by move: h; rewrite lee_fin.
have hR : Num.sqrt cf <= 2*Num.sqrt c.
  by rewrite -(ler_sqr (sqrtr_ge0 _) (mulr_ge0 hM0 (sqrtr_ge0 _)))
    exprMn (sqr_sqrtr hcf0) (sqr_sqrtr hC).
have h := le_trans hbW (le_trans (ler_norm w) (le_trans hBound (ler_wpM2r (sqrtr_ge0 b) hR))).
case: (eqVneq b 0)=> [->|hb0].
  by rewrite sqrtr0 mulr_ge0 ?sqrtr_ge0 ?ler0n.
have hbPos : 0 < b by rewrite lt_neqAle eq_sym hb0 hbNonneg.
have hBroot : 0 < Num.sqrt b by rewrite sqrtr_gt0.
have e1 : 2^-1*b=(Num.sqrt b)*(2^-1*Num.sqrt b).
  rewrite -{1}(sqr_sqrtr hbNonneg).
  ring.
rewrite e1 [2*Num.sqrt c*Num.sqrt b]mulrC (ler_pM2l hBroot)
  [2^-1*_]mulrC (ler_pdivrMr _ _ (ltr0n R 2)) in h.
have e : 2*Num.sqrt c*2=4*Num.sqrt c by ring.
by rewrite e in h.
Qed.
End InteriorDirichletStability.
