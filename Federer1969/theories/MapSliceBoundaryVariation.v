(** Federer (1969), 4.3.1, p. 436: the inequality
      ||boundary(T restricted psi)||(w) <=
        2^m F_K(psi) [||T|| + ||boundary T||](w)
    for a normal current T with spt T in K, psi in D^(m-n)(U) and a
    nonnegative continuous function w on U; here F_K(psi) is the flat
    seminorm of 4.1.12, p. 367.  We write n = j + 1 and m = k + n.
    By 4.1.7, p. 356,
      boundary(T restricted psi) =
        (-1)^k [(boundary T) restricted psi - T restricted d psi],
    and 1.8.1, p. 39, bounds the comass of psi(x) wedge chi(x) and
    d psi(x) wedge chi(x) by 2^m F_K(psi) ||chi(x)|| for x in K.  The
    variation measures are compared on K(U)^+ through the gauge of
    4.1.5, p. 350; a cutoff equal to 1 on K passes to every
    nonnegative continuous w.  The file also proves
    M(boundary(T restricted psi)) < infinity for normal T. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology num_normedtype
  pseudometric_normed_Zmodule normed_module.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct AlternatingForms
  AlternatingProduct ScalarCoefficients
  CurrentFormBinomialWedge CurrentDomain CurrentCoefficientNorms
  CurrentSpaces CurrentMultivectorDual MultivectorDualSealed
  ContinuousDualUP RealFunctionalNormUP CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentRadonSupport CurrentContraction
  CurrentContractionSupport CurrentTestFormProduct CurrentBoundary
  CurrentBoundarySupport CurrentBoundaryContraction CurrentDegreeTransport
  CurrentDegreeTransportIdentity SmoothCurrentExteriorDerivative
  NormalCurrentsUP NormalCurrentBoundary NormalCurrentSmoothContraction
  IntegralCurrentInclusions CurrentMassUP CurrentMassSealed
  SmoothCompactSet SmoothFunctionTopology SmoothFunctionSeminormFamily
  SmoothDerivativeSeminormUP
  SmoothFunctionSpaceUP SmoothTestSpaces SmoothTestEvaluation
  CurrentFlatFormSeminormLaws CurrentFlatFormSeminormSealed
  DistributionVariationDomain DistributionVariationUP
  DistributionVariationBasic DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP FunctionLatticeUP
  CompactSupportFunctionUP PartialFunctionBasic SummableRealFunctionUP
  SummableRealArithmetic MeasureUP MeasureAlmostUP MeasureAlmostBasic
  PartialExtendedOrderLoci MeasureIntegralUP MeasureIntegralComparison
  MeasureIntegralUniqueness MeasureIntegralBounds CompactCutoffUP
  CompactCutoff IsotropyGroupTopology RadonMeasureUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [map_slice_binomial_exp2]: the binomial coefficients
    satisfy C(i,l) <= 2^i, the source of the factor 2^m in Federer
    4.3.1, p. 436, through 1.8.1, p. 39.  Supporting lemma. *)
Lemma map_slice_binomial_exp2 i l:('C(i,l)<=2^i)%N.
Proof.
elim:i l=>[|i IH] [|l]//;first by rewrite bin0 expn_gt0.
by rewrite binS expnS mul2n -addnn leq_add.
Qed.

Section MapSliceRepresentedValueBound.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable N:nat.
Local Notation X:=(R_n R N).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU : clear implicits.
Local Notation UT:=(current_domain R N U).
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation value d:=(@current_value R h2 N U hU d).
Local Notation AN d:=(@current_form_comass R h2 N d).
Local Notation evU d:=(@current_test_value R h2 N U hU d).
Local Notation rep d:=(@is_integration_representable_current R h2 N d U hU).
Local Notation Tr a b e:=(@current_degree_transport R h2 N U hU a b e).
Local Notation spt d:=(@current_support R h2 N U hU d).

(** Source for [map_slice_represented_value_bound]: |T(phi)| <=
    ||T||(G) whenever ||phi(x)|| <= G(x) for x in spt T, Federer
    4.1.5, p. 350, and 4.1.7, p. 355, as used for the estimates of
    4.3.1, p. 436.  Supporting lemma; ||T||(G) is the integral b. *)
Lemma map_slice_represented_value_bound a (V:C a) (hV:rep a V)
    (phi:DT a) (G:UT->R) (b:R):
  is_measure_integral (@NormalisedCurrent.measure R h2 N a U hU V hV)
    (real_total_integrand G) b%:E->
  (forall x:UT,spt a V (set_val x)->AN a (evU a phi (set_val x))<=G x)->
  `|value a V phi|<=b.
Proof.
move=>hI hG.
pose mu:=@NormalisedCurrent.measure R h2 N a U hU V hV.
pose xi:=@NormalisedCurrent.auxiliary_density R h2 N a U hU V hV.
have hNormal:=@NormalisedCurrent.laws R h2 N a U hU V hV.
have hBase:=normalised_distribution_representation_laws hNormal.
have hm:=distribution_representation_measure hBase.
have hSource:=distribution_representation_action hBase phi.
change (is_measure_integral mu (real_total_integrand
  (fun x:UT=>@MultivectorDual.evaluation R X a (xi x)
    (evU a phi (set_val x))))
  (value a V phi)%:E) in hSource.
have hNeg:=real_total_integral_scale hm (-1) hSource.
have hSupport:measure_almost_everywhere mu
    [set x:UT|spt a V (set_val x)].
  exact:(@current_radon_outside_support_null R h2 N a U hU V hV).
have hPoint x:spt a V (set_val x)->
    `|@MultivectorDual.evaluation R X a (xi x) (evU a phi (set_val x))|<=
      G x.
  move=>hx.
  have hPair:=real_functional_norm_bound
    (continuous_dual_norm_laws (@current_multivector_continuous_dual R h2 N
      a) (xi x)) (evU a phi (set_val x)).
  have hUnit:=normalised_distribution_density_unit_bound hNormal x.
  have hA:0<=AN a (evU a phi (set_val x)):=real_seminorm_nonnegative
    (@current_form_comass_real_norm R h2 N a).1 _.
  apply:le_trans hPair _;apply:le_trans (ler_wpM2r hA hUnit) _.
  by rewrite mul1r;exact:hG.
have hOrder (u:UT->R):(forall x,spt a V (set_val x)->u x<=G x)->
    measure_almost_everywhere mu
      (partial_extended_le_locus (real_total_integrand u)
        (real_total_integrand G)).
  move=>hu;apply:(measure_almost_everywhere_mono hm _ hSupport)=>x hx.
  exists (u x)%:E,(G x)%:E.
  split;first by rewrite real_total_integrand_graph.
  split;first by rewrite real_total_integrand_graph.
  by rewrite lee_fin;exact:hu.
rewrite ler_norml;apply/andP;split.
- have hN x:spt a V (set_val x)->-1*@MultivectorDual.evaluation R X a
      (xi x) (evU a phi (set_val x))<=G x.
    move=>hx;rewrite mulN1r;apply:le_trans (hPoint x hx).
    by rewrite -[X in _<=X]normrN ler_norm.
  have hle:=measure_integral_monotone hm hNeg hI (hOrder _ hN).
  by rewrite lee_fin mulN1r lerNl in hle.
- have hle:=measure_integral_monotone hm hSource hI (hOrder _ (fun x hx=>
    le_trans (ler_norm _) (hPoint x hx))).
  by rewrite lee_fin in hle.
Qed.

(** Source for [map_slice_transport_value_bound]: the same bound for
    a current identified with V through equal degrees, Federer 4.1.7,
    p. 356, as used in 4.3.1, p. 436.  Supporting lemma. *)
Lemma map_slice_transport_value_bound a b c (e1:a=b) (e2:b=c) (V:C a)
    (hV:rep a V) (phi:DT c) (G:UT->R) (r:R):
  is_measure_integral (@NormalisedCurrent.measure R h2 N a U hU V hV)
    (real_total_integrand G) r%:E->
  (forall x:UT,spt a V (set_val x)->AN c (evU c phi (set_val x))<=G x)->
  `|value c (Tr b c e2 (Tr a b e1 V)) phi|<=r.
Proof.
case:c /e2 in phi *;case:b /e1 in phi *.
rewrite !current_degree_transport_identity.
exact:map_slice_represented_value_bound.
Qed.

(** Source for [map_slice_transport_support]: a current identified
    through equal degrees has the same support, Federer 4.1.7, p. 356.
    Supporting lemma. *)
Lemma map_slice_transport_support a b (e:a=b) (V:C a):
  spt b (Tr a b e V)=spt a V.
Proof. by case:b /e;rewrite current_degree_transport_identity. Qed.
End MapSliceRepresentedValueBound.

Section MapSliceBoundaryVariation.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N j k:nat.
Local Notation n:=j.+1.
Local Notation X:=(R_n R N).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU : clear implicits.
Local Notation UT:=(current_domain R N U).
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation E d:=(@current_smooth_space R h2 N U hU d).
Local Notation value d:=(@current_value R h2 N U hU d).
Local Notation AN d:=(@current_form_comass R h2 N d).
Local Notation hAN d:=(@current_form_comass_real_norm R h2 N d).
Local Notation ZK d:=(A_m X R^o d).
Local Notation evU d:=(@current_test_value R h2 N U hU d).
Local Notation ev d:=(@current_smooth_value R h2 N U hU d).
Local Notation hE d:=(@current_smooth_space_laws R h2 N U hU d).
Local Notation Dk d:=(@current_smooth_derivatives R h2 N U hU d).
Local Notation hD d:=(@current_smooth_derivative_laws R h2 N U hU d).
Local Notation nu d:=(smooth_function_derivative_seminorm (hD d)).
Local Notation inc d:=(smooth_test_inclusion (hE d)).
Local Notation rep d:=(@is_integration_representable_current R h2 N d U hU).
Local Notation normal d:=(@is_normal_current R h2 N U hU d).
Local Notation Tr a b e:=(@current_degree_transport R h2 N U hU a b e).
Local Notation spt d:=(@current_support R h2 N U hU d).
Local Notation bd d:=(@current_boundary R h2 N d U hU).
Local Notation P a b:=(@current_contraction R h2 N a b U hU).
Local Notation dS d:=(@smooth_current_exterior_derivative R h2 N d U hU).
Local Notation M d:=(@CurrentMass.value R h2 N d U hU).
Local Notation contract psi T:=(P k n (inc k psi) T).
Local Notation Flat K:=(@current_flat_test_seminorm R h2 N k U hU K).
Local Notation Kplus:=(positive_function_lattice
  (@compactly_supported_continuous_functions R UT)).
Local Notation mu d V hV:=(@NormalisedCurrent.measure R h2 N d U hU V hV).

(** Source for [map_slice_smooth_value_bound]: ||gamma(x)|| <=
    sup {||gamma(z)|| : z in K} for x in K, the bound behind F_K of
    4.1.12, p. 367, used in Federer 4.3.1, p. 436.  Supporting
    lemma. *)
Lemma map_slice_smooth_value_bound (K:smooth_compact_set hNX U) d
    (gamma:E d) (x:UT):
  smooth_compact_carrier K (set_val x)->
  AN d (ev d gamma (set_val x))<=nu d K 0%N gamma.
Proof.
move=>hx.
have h:=@smooth_derivative_seminorm_bound R X (ZK d) NX (AN d) hNX (hAN d)
  U (E d) (Dk d) K 0%N (nu d K 0%N)
  (smooth_function_derivative_seminorm_laws (hD d) K 0%N) gamma 0%N
  (leqnn 0%N) (set_val x) hx.
rewrite (@smooth_derivative_zero_norm R X (ZK d) NX (AN d) hNX (hAN d) U
  (E d) (ev d) (Dk d) (hD d) gamma (set_val x) (set_valP x)) in h.
exact:h.
Qed.

(** Source for [map_slice_flat_seminorm_bounds]: for x in K,
    ||psi(x)|| <= F_K(psi) and ||d psi(x)|| <= F_K(psi), Federer
    4.1.12, p. 367, as used in 4.3.1, p. 436.  Supporting lemma. *)
Lemma map_slice_flat_seminorm_bounds (K:smooth_compact_set hNX U)
    (psi:DT k) (x:UT):
  smooth_compact_carrier K (set_val x)->
  AN k (ev k (inc k psi) (set_val x))<=Flat K psi /\
  AN k.+1 (ev k.+1 (dS k (inc k psi)) (set_val x))<=Flat K psi.
Proof.
move=>hx.
rewrite /current_flat_test_seminorm current_flat_form_seminorm_formula.
split;apply:le_trans (map_slice_smooth_value_bound _ hx) _.
- by rewrite le_max lexx.
- by rewrite le_max lexx orbT.
Qed.

(** Source for [federer_4_3_1_boundary_contraction_finite_mass]:
    M(boundary(T restricted psi)) < infinity for normal T and psi in
    D^(m-n)(U), the hypothesis of the estimates of Federer 4.3.1,
    p. 436, by 4.1.7, pp. 356-358.  Direct formalisation. *)
Theorem federer_4_3_1_boundary_contraction_finite_mass (T:C (k+n))
    (psi:DT k):
  normal (k+n) T->(M j (bd j (contract psi T))< +oo)%E.
Proof.
move=>hN.
have hC:=@normal_current_smooth_contraction R h2 N U hU k n (inc k psi) T hN.
have hB:=@normal_current_boundary R h2 N U hU j (contract psi T) hC.
exact:(normal_current_flat_finite_mass hB).2.
Qed.
(** Source for [map_slice_boundary_gauge_bound]: "||boundary(T
    restricted psi)||(w) <= 2^m F_K(psi) [||T|| + ||boundary T||](w)"
    for w in K(U)^+, Federer 4.3.1, p. 436, from 4.1.7, p. 356, 1.8.1,
    p. 39, and the gauge of 4.1.5, p. 350.  Supporting lemma; bS, bT
    and bdT are the three integrals of h. *)
Lemma map_slice_boundary_gauge_bound (K:smooth_compact_set hNX U)
    (T:C (k+n)) (hK:spt (k+n) T `<=` smooth_compact_carrier K) (psi:DT k)
    (hS:rep j (bd j (contract psi T))) (hT:rep (k+n) T)
    (hdT:rep (k+j) (bd (k+j) (Tr _ _ (addnS k j) T)))
    (h:UT->R) (bS bT bdT:R):
  Kplus h->
  is_measure_integral (mu j (bd j (contract psi T)) hS)
    (real_total_integrand h) bS%:E->
  is_measure_integral (mu (k+n) T hT) (real_total_integrand h) bT%:E->
  is_measure_integral (mu (k+j) (bd (k+j) (Tr _ _ (addnS k j) T)) hdT)
    (real_total_integrand h) bdT%:E->
  bS<=2^+(k+n)*Flat K psi*(bT+bdT).
Proof.
move=>hH hIS hIT hIdT.
pose T0:=Tr _ _ (addnS k j) T.
pose c:=2^+(k+n)*Flat K psi.
have hNS:=@NormalisedCurrent.laws R h2 N j U hU _ hS.
have[b [hGauge hIb]]:=normalised_distribution_original_gauge hNS hH.
have hb:=measure_integral_unique hIb hIS.
have hmT:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 N (k+n) U hU T hT)).
have hmdT:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 N (k+j) U hU _ hdT)).
have hBin a l:(a<=k+n)%N->('C(a,l)%:R:R)<=2^+(k+n).
  move=>ha;rewrite -natrX ler_nat.
  apply:leq_trans (map_slice_binomial_exp2 a l) _.
  by rewrite leq_pexp2l.
have hWedge a l (alpha:ZK a) (beta:ZK l) x:(a+l<=k+n)%N->
    smooth_compact_carrier K (set_val x)->AN a alpha<=Flat K psi->
    AN l beta<=h x->
    AN (a+l) (form_wedge h2 (scalar_bilinear R) alpha beta)<=c*h x.
  move=>hal hx ha hl.
  apply:le_trans (current_comass_binomial_wedge h2 alpha beta) _.
  rewrite /c -mulrA;apply:ler_pM.
  - exact:ler0n.
  - by apply:mulr_ge0;exact:(real_seminorm_nonnegative (hAN _).1).
  - exact:hBin.
  - apply:ler_pM=>//;exact:(real_seminorm_nonnegative (hAN _).1).
have hBound:=distribution_variation_least_finite_bound hGauge
  (b:=c*(bT+bdT)) _.
rewrite hb lee_fin in hBound;apply:hBound=>chi hChi.
have hId:=@current_boundary_contraction R h2 N k j U hU T0 (inc k psi).
rewrite /T0 current_degree_transport_roundtrip in hId.
have hV:=congr1 (fun Q=>@current_value R h2 N U hU j Q chi) hId.
move:hV;rewrite /= linearD linearZ hom_addE hom_scaleE.
rewrite !current_contraction_evaluation=>hV.
set vS:=@current_value R h2 N U hU j _ chi.
set A:=@current_value R h2 N U hU (k+j) _ _ in hV.
set B:=@current_value R h2 N U hU (k.+1+j) _ _ in hV.
have hAbs:`|vS|=`|A-B|.
  rewrite hV [B+_]addrC addrK normrM normrX normrN1 expr1n mul1r.
  by [].
have hA:`|A|<=c*bdT.
  apply:(map_slice_represented_value_bound
    (real_total_integral_scale hmdT c hIdT))=>x hx.
  have hxT:spt (k+n) T (set_val x).
    rewrite -(map_slice_transport_support (addnS k j)).
    exact:(current_boundary_support_subset hx).
  rewrite (current_test_form_product_values _ _ (set_valP x)).
  apply:hWedge;first by rewrite addnS.
  - exact:hK.
  - exact:(map_slice_flat_seminorm_bounds psi (hK _ hxT)).1.
  - exact:hChi.
have hB:`|B|<=c*bT.
  apply:(map_slice_transport_value_bound _ _
    (real_total_integral_scale hmT c hIT))=>x hx.
  rewrite (current_test_form_product_values _ _ (set_valP x)).
  apply:hWedge;first by rewrite addSnnS.
  - exact:hK.
  - exact:(map_slice_flat_seminorm_bounds psi (hK _ hx)).2.
  - exact:hChi.
apply:le_trans (ler_norm _) _;rewrite hAbs.
apply:le_trans (ler_normB _ _) _.
by rewrite mulrDr addrC;apply:lerD.
Qed.
(** Source for [federer_4_3_1_boundary_contraction_variation]:
    "||boundary(T restricted psi)||(|g - f| sigma^(n-1)) <= 2^m F_K(psi)
    [||T|| + ||boundary T||](|g - f| sigma^(n-1))", Federer 4.3.1,
    p. 436, for T normal with spt T in K (T in N_(m,K)(U)) and psi in
    D^(m-n)(U).  Direct formalisation for every nonnegative continuous
    function w on U in place of |g - f| sigma^(n-1); ||S||(w) is the
    lower integral of w with respect to ||S||, and boundary T is the
    boundary of T in degree m = (k + j) + 1. *)
Theorem federer_4_3_1_boundary_contraction_variation
    (K:smooth_compact_set hNX U) (T:C (k+n)) (psi:DT k) (w:UT->R):
  @normal_currents_supported_in R h2 N U hU (k+n) K T->
  continuous (w:UT->R^o)->(forall x,0<=w x)->
  forall (hS:rep j (bd j (contract psi T))) (hT:rep (k+n) T)
    (hdT:rep (k+j) (bd (k+j) (Tr _ _ (addnS k j) T))),
  (measure_lower_integral (mu j _ hS) (real_total_integrand w)<=
    (2^+(k+n)*Flat K psi)%:E*
    (measure_lower_integral (mu (k+n) T hT) (real_total_integrand w)+
     measure_lower_integral (mu (k+j) _ hdT) (real_total_integrand w)))%E.
Proof.
move=>[_ hK] hw hw0 hS hT hdT.
pose c:=2^+(k+n)*Flat K psi.
have hc:0<=c.
  apply:mulr_ge0;first exact:exprn_ge0.
  exact:(real_seminorm_nonnegative
    (@current_flat_test_is_seminorm R h2 N k U hU K) psi).
have hNS:=@NormalisedCurrent.laws R h2 N j U hU _ hS.
have hNT:=@NormalisedCurrent.laws R h2 N (k+n) U hU T hT.
have hNdT:=@NormalisedCurrent.laws R h2 N (k+j) U hU _ hdT.
have hmS:=distribution_representation_measure
  (normalised_distribution_representation_laws hNS).
have hrS:=distribution_representation_radon
  (normalised_distribution_representation_laws hNS).
have hmT:=distribution_representation_measure
  (normalised_distribution_representation_laws hNT).
have hmdT:=distribution_representation_measure
  (normalised_distribution_representation_laws hNdT).
(* the cutoff *)
pose KU:=set_val @^-1` smooth_compact_carrier K:set UT.
have hKU:compact KU.
  exact:(@set_type_compact_preimage (real_norm_metric_space hNX) U
    (smooth_compact_carrier K) (smooth_compact_is_compact K)
    (smooth_compact_in_domain K)).
have[hzK hz01 hz1]:=compact_cutoff_specification R (radon_hausdorff hrS)
  (radon_locally_compact hrS) hKU.
set z:=compact_cutoff _ _ _ _ in hzK hz01 hz1.
pose h:=fun x:UT=>z x*w x.
have hH:Kplus h.
  split;last by move=>x;apply:mulr_ge0;[case/andP:(hz01 x)|exact:hw0].
  split.
    by move=>x;apply:continuousM;[exact:hzK.1|exact:hw].
  have hzero:forall x,~real_function_support z x->h x=0.
    by move=>x hx;rewrite /h (real_function_zero_off_support hx) mul0r.
  have:=real_function_compact_support_in_closed_set hzK.2
    (@real_function_support_closed R UT z) hzero.
  exact.
have[bS [_ hIS]]:=normalised_distribution_original_gauge hNS hH.
have[bT [_ hIT]]:=normalised_distribution_original_gauge hNT hH.
have[bdT [_ hIdT]]:=normalised_distribution_original_gauge hNdT hH.
have hGauge:=map_slice_boundary_gauge_bound hK hH hIS hIT hIdT.
have hLow (d:nat) (V:C d) (hV:rep d V) (b:R):
    is_measure_integral (mu d V hV) (real_total_integrand h) b%:E->
    b%:E=measure_lower_integral (mu d V hV) (real_total_integrand h).
  move=>hI;exact:(measure_lower_integral_unique hI.2.2
    (measure_lower_integral_specification _ _)).
have hLe (d:nat) (V:C d) (hV:rep d V):
    (measure_lower_integral (mu d V hV) (real_total_integrand h)<=
     measure_lower_integral (mu d V hV) (real_total_integrand w))%E.
  have hm:=distribution_representation_measure
    (normalised_distribution_representation_laws
      (@NormalisedCurrent.laws R h2 N d U hU V hV)).
  apply:(measure_lower_integral_monotone hm).
  apply:(measure_almost_everywhere_mono hm _
    (measure_almost_everywhere_true hm))=>x _.
  exists (h x)%:E,(w x)%:E.
  split;first by rewrite real_total_integrand_graph.
  split;first by rewrite real_total_integrand_graph.
  rewrite lee_fin /h;case/andP:(hz01 x)=>hz0 hz1'.
  by rewrite -[X in _<=X]mul1r;apply:ler_wpM2r.
have hSupp:measure_almost_everywhere (mu j _ hS)
    [set x:UT|spt j (bd j (contract psi T)) (set_val x)].
  exact:(@current_radon_outside_support_null R h2 N j U hU _ hS).
have hWS:(measure_lower_integral (mu j _ hS) (real_total_integrand w)<=
    measure_lower_integral (mu j _ hS) (real_total_integrand h))%E.
  apply:(measure_lower_integral_monotone hmS).
  apply:(measure_almost_everywhere_mono hmS _ hSupp)=>x hx.
  exists (w x)%:E,(h x)%:E.
  split;first by rewrite real_total_integrand_graph.
  split;first by rewrite real_total_integrand_graph.
  have hxK:KU x.
    apply:hK;apply:current_contraction_support_subset.
    exact:(current_boundary_support_subset hx).
  by rewrite /h (hz1 x hxK) mul1r.
apply:le_trans hWS _;rewrite -(hLow _ _ _ _ hIS).
apply:le_trans (_:(c*(bT+bdT))%:E<=_)%E;first by rewrite lee_fin.
rewrite EFinM EFinD;apply:lee_wpmul2l;first by rewrite lee_fin.
rewrite (hLow _ _ _ _ hIT) (hLow _ _ _ _ hIdT).
by apply:leeD;exact:hLe.
Qed.
End MapSliceBoundaryVariation.
