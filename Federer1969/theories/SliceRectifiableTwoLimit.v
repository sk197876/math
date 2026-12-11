(** Federer (1969), 4.3.8 (2), p. 444: passage from a countable
    F_J-dense family of test forms to all test forms in D^(m-n)(U).

    Proof detail supplied (Federer passes over it; his computation
    gives the identity of (2) for each psi with an L^n null set
    depending on psi).  Fix y such that ||zeta_y|| is H^(m-n)
    summable, S = <H^m ^ xi, F, y> satisfies |S(phi)| <= c F_J(phi),
    and S(chi) = int <zeta_y, chi> dH^(m-n) for every chi of the
    family.  Given psi, choose chi_j in the family with F_J(psi -
    chi_j) < 1/(j+2).  Then, by 1.8.1 and 4.1.12,
      |<zeta_y(x), chi_j(x) - psi(x)>| <= ||zeta_y(x)|| / (j+2),
      |<zeta_y(x), chi_j(x)>| <= (F_J(psi) + 1) ||zeta_y(x)||,
    so <zeta_y, psi> is H^(m-n) measurable (2.3.2) and summable, and
    by dominated convergence (2.4.11) S(chi_j) tends to its integral;
    also S(chi_j) tends to S(psi), since |S(chi_j - psi)| <= c/(j+2).
    Here m = k + n. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology normedtype.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  HausdorffMeasure MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasurableFunctionUP ExteriorGrading AlternatingForms
  AlternatingPairing
  PairingLinear RealMetricBackground SmoothCompactSet SmoothTestSpaces
  NormDifferentialUP
  CurrentSpaces SummableRealFunctionUP SummableRealArithmetic
  PartialFunctionUP PartialFunctionBasic PartialAbsolutePartsGraph
  PartialExtendedOrderLoci MeasureAbsoluteSummability
  RealTotalMeasurabilityProjection TotalScalarMeasurability
  ScalarCountableEmbedding MeasurableTotalLimits
  VectorDaniellPairingMeasurability FlatChainsModNuRealLimits
  ExtendedRealOrderLimit ExtendedIncreasingLimitSupremum
  CurrentSliceFlatLength CurrentCoefficientNorms
  CurrentFlatFormSeminormLaws MapSliceTestDense CurrentRectifiableFieldUP
  SliceRectifiableContractionGenerator SliceRectifiableContractionClosure
  SliceRectifiableZeta SliceRectifiableTwoFibre
  SliceRectifiableTwoMassFibre.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceRectifiableTwoLimit.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XI:=(inner_metric_space (@euclidean_inner_productP R N)).
Local Notation Hk:=(@hausdorff_measure R XI k).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable K:smooth_compact_set hNX U.
Variable xi:X->exterior_power X (k+n).
Hypothesis hXi:@is_current_rectifiable_field R h2 N (k+n) U K xi.
Variable F:X->Y.
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation tX d psi:=(@current_test_value R h2 N U hU d psi).
Local Notation value d:=(@current_value R h2 N U hU d).
Local Notation ff:=(slice_rectifiable_fibre_field h2 xi F).
Local Notation VN d:=(@current_vector_mass R h2 N d).
Local Notation Flat J:=(@current_flat_test_seminorm R h2 N k U hU J).
Local Notation PT f:=(@partial_function_total XI (real_line_metric R) f).

(** Source for [slice_rectifiable_two_test_limit]: from a countable
    F_J-dense family to every psi in D^(m-n)(U) in "<H^m ^ xi, F, y>
    = (H^(m-n) restricted f^-1{y}) ^ zeta", Federer 4.3.8 (2),
    p. 444, at one y (4.1.7, p. 356; 2.4.11, p. 89).  Supporting
    lemma (proof detail in the header). *)
Lemma slice_rectifiable_two_test_limit (J:smooth_compact_set hNX U)
    (C0:set (DT k)) (y:Y) (S:@current_space R h2 N U hU k) (c:R):
  smooth_compact_carrier K `<=` smooth_compact_carrier J->
  (forall (psi:DT k) (eps:R),0<eps->exists chi,C0 chi /\
    Flat J (psi-chi)<eps)->
  0<=c->(forall phi,`|value k S phi|<=c*Flat J phi)->
  is_measure_summable Hk (real_total_integrand (fun x=>VN k (ff y x)))->
  (forall chi,C0 chi->is_measure_integral Hk (real_total_integrand
    (fun x=>pairing (ff y x) (tX k chi x))) (value k S chi)%:E)->
  forall psi:DT k,is_measure_integral Hk (real_total_integrand
    (fun x=>pairing (ff y x) (tX k psi x))) (value k S psi)%:E.
Proof.
move=>hKJ hC hc hS [v hv] hI psi.
have hk:=@hausdorff_measure_is_measure R XI k.
have[hpos hsmall]:=@slice_rectifiable_vanishing_step R 1 ltr01.
have[chi hchi]:=choice (fun j:nat=>hC psi _ (hpos j).1).
pose f j x:=pairing (ff y x) (tX k (chi j) x).
pose g x:=pairing (ff y x) (tX k psi x).
pose H x:=(Flat J psi+1)*VN k (ff y x).
have hB phi x:=@slice_rectifiable_two_fibre_test_bound R h2 N n k U hU K xi
  hXi F J y x phi hKJ.
have hV0 x:0<=VN k (ff y x).
  exact:(real_seminorm_nonnegative (current_vector_mass_real_norm h2 N k).1).
have hdist j x:`|f j x-g x|<=VN k (ff y x)*(1/(j.+2)%:R).
  have->:f j x-g x=pairing (ff y x) (tX k (chi j-psi) x).
    by rewrite map_slice_test_value_sub -!pairing_rightE linearB.
  apply:(le_trans (hB _ x));apply:ler_wpM2l=>//.
  rewrite (real_seminorm_subtract
    (@current_flat_test_is_seminorm R h2 N k U hU J)).
  exact:ltW (hchi j).2.
have hdom j x:`|f j x|<=H x.
  have->:f j x=g x+(f j x-g x) by rewrite addrC subrK.
  apply:(le_trans (ler_normD _ _));rewrite /H mulrDl mul1r.
  rewrite (mulrC (Flat J psi));apply:lerD;first exact:hB.
  apply:(le_trans (hdist j x));apply:ler_piMr=>//.
  exact:ltW (hpos j).2.
have hlim x:extended_order_limit (fun j=>(f j x)%:E) (g x)%:E.
  apply:(@slice_rectifiable_real_order_limit R _ _ (VN k (ff y x)))=>e he.
  have[M hM]:=hsmall e he;exists M=>j hj.
  by apply:(le_trans (hdist j x));apply:ler_wpM2l=>//;exact:ltW (hM j hj).
have hfm j:is_measure_measurable_function Hk (PT (f j)).
  exact:(real_total_measurability_projection hk (hI _ (hchi j).1).1).
have hgm:is_measure_measurable_function Hk (PT g).
  apply:(measurable_total_functions_almost_limit hk hfm
    (measure_almost_everywhere_true hk))=>x _.
  exact:(real_line_cvg_eps (nu_order_limit_eps (hlim x))).
have hR:=scalar_real_integrand_measurable hk
  (real_total_scalar_measurable hk hgm).
have hH:is_measure_summable Hk (real_total_integrand H).
  by exists ((Flat J psi+1)*v);exact:(real_total_integral_scale hk _ hv).
have hDg:measure_almost_everywhere Hk (partial_extended_le_locus
    (partial_extended_function_absolute_value (real_total_integrand g))
    (real_total_integrand H)).
  apply:(measure_almost_everywhere_mono hk _
    (measure_almost_everywhere_true hk))=>x _.
  exists (`|g x|)%:E,(H x)%:E;split.
    exists (g x)%:E;split;first exact/real_total_integrand_graph.
    by rewrite abse_EFin.
  split;first exact/real_total_integrand_graph.
  rewrite lee_fin;apply:(le_trans (hB psi x)).
  by rewrite /H mulrC ler_wpM2r // lerDl.
have[b hb]:=(measure_dominated_summable hk hR hH hDg).1.
have hlimI:=@real_pointwise_dominated_known_integral_limit R _ Hk hk f g H
  (fun j=>value k S (chi j)) b hH (fun j=>hI _ (hchi j).1) hb hdom hlim.
have hlimV:extended_order_limit (fun j=>(value k S (chi j))%:E)
    (value k S psi)%:E.
  apply:(@slice_rectifiable_real_order_limit R _ _ c)=>e he.
  have[M hM]:=hsmall e he;exists M=>j hj.
  have->:value k S (chi j)-value k S psi=-value k S (psi-chi j).
    by rewrite linearB /= opprB.
  rewrite normrN;apply:(le_trans (hS _)).
  exact:(ler_wpM2l hc (ltW (lt_trans (hchi j).2 (hM j hj)))).
by rewrite -(extended_order_limit_unique hlimI hlimV).
Qed.

End SliceRectifiableTwoLimit.
