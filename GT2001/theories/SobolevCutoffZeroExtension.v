(** Gilbarg and Trudinger (2001), §7.3, (7.16) and (7.18), pp. 149–151,
    with §7.5, pp. 153–154. For zeta smooth with compact support in
    Omega and u in W^{1,p}(Omega), the function equal to zeta u on Omega
    and to 0 on R^n \ Omega lies in W^{1,p}(R^n); its weak derivatives
    are zeta D_j u + u D_j zeta on Omega and 0 outside. The identity
    (7.16) on R^n for a test phi of D(R^n) follows from (7.16) on Omega
    for the tests phi zeta and phi D_j zeta of D(Omega) (Federer 4.1.1,
    pp. 343–345). The vector form treats each coordinate (§7.5, p. 153). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormMetric
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  NormDifferentialUP NormBoundedLinearTopology NormClassOneUP
  NormClassOneRestriction NormRegularity NormRegularityOperations
  LocalUniquenessExample FiniteCoordinates Distributions
  DistributionIteratedDerivative SymmetricMultiIndices
  SymmetricMonomialTuples SmoothTestEvaluation MeasureUP MeasureBasic
  MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableRestriction MeasureIntegralUP
  MeasureSubsetIntegral RestrictedIntegralIdentity RealSubsetIntegralGraph
  RealSubsetIntegralAgreement SummableRealFunctionUP SummableRealArithmetic
  MeasureLpAlmostEquality TotalScalarLpUP TotalScalarCutoff
  TotalLpPairingBound TotalScalarPairingValue LpConjugatePair
  ConjugateExponents.
From GT2001 Require Import WeakDerivative SobolevSpaces
  SobolevTraceGradientApproximation SobolevLocalIntegrability
  SobolevLonePassage SobolevCompactTestLp SobolevProductTest
  MollificationLpRestriction SobolevVectorMaps SobolevCutoffProduct.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CutoffZeroExtension.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun s : R^o => `|s|).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation ex := (@coordinate_basis R n).
Local Notation oi := (@gt_one_coordinate_multiindex n).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Hypothesis hT : forall x : XT, setT x -> norm_domain_interior NX setT x.
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD :=
  (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation Q := (@distribution_test_iterated_derivative R X R^o NX NS GX
  GS U hU E ev hE D hD).
Local Notation diff j theta :=
  (tv (Q (symmetric_monomial_tuple ex (oi j)) theta)).
Local Notation DT1 := (@distribution_test_space R X R^o NX NS GX GS setT hT).
Local Notation tv1 := (@distribution_test_value R X R^o NX NS GX GS setT hT).
Local Notation E1 := (@distribution_smooth_space R X R^o NX NS GX GS setT hT).
Local Notation ev1 := (@distribution_smooth_value R X R^o NX NS GX GS setT hT).
Local Notation hE1 := (@distribution_smooth_laws R X R^o NX NS GX GS setT hT).
Local Notation D1 :=
  (@distribution_smooth_derivatives R X R^o NX NS GX GS setT hT).
Local Notation hD1 :=
  (@distribution_smooth_derivative_laws R X R^o NX NS GX GS setT hT).
Local Notation Q1 := (@distribution_test_iterated_derivative R X R^o NX NS GX
  GS setT hT E1 ev1 hE1 D1 hD1).
Local Notation diff1 j phi :=
  (tv1 (Q1 (symmetric_monomial_tuple ex (oi j)) phi)).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hMu := (measure_restrict_is_measure hLeb (U : set T)).
Local Notation nuT := (measure_restrict Leb (setT : set T)).
Local Notation L p := (total_scalar_lp mu p%:E).
Local Notation LT p := (total_scalar_lp nuT p%:E).
Local Notation Int f a :=
  (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation Sub A f a :=
  (is_measure_subset_integral Leb (A : set T) (real_total_integrand f) a%:E).
Local Notation Weak a f v := (@has_weak_derivative R n U hU 1%N a f v).
Local Notation WeakT a f v := (@has_weak_derivative R n setT hT 1%N a f v).
Variables (p mass : R).
Hypotheses (hp : 1 < p) (hMass0 : 0 <= mass) (hMass : mu setT = mass%:E).
Local Notation q := (finite_conjugate_exponent p).
Variables (zeta : X -> R^o) (Dz : X -> Hom X R^o) (K : set XT).
Hypotheses (hK : compact K) (hKU : K `<=` U)
  (hZ : norm_class_all_orders GX GS U zeta)
  (hDz : is_norm_class_one_field NX NS U zeta Dz)
  (hZ0 : forall x, ~ K x -> zeta x = 0).

(** Source for [extension_domain_measurable]: the open set Omega is
    Lebesgue measurable, Federer 4.1.1, p. 346. *)
Local Lemma extension_domain_measurable : measure_measurable Leb (U : set T).
Proof.
have hOpen : @open XT U.
  rewrite openE=> x hx.
  exact: (@norm_domain_interior_neighbourhood R X NX GX U x).1 (@hU x hx).
exact: (@euclidean_distribution_measure_open R n U hOpen).
Qed.

(** Source for [cutoff_outside]: zeta vanishes outside Omega, since
    its support K lies in Omega. *)
Local Lemma cutoff_outside x : ~ U x -> zeta x = 0.
Proof. by move=> hx; apply: hZ0=> hKx; apply: hx; exact: hKU x hKx. Qed.

(** Source for [whole_lp]: the extension by zero of a function in
    L^q(Omega) lies in L^q(R^n), Gilbarg and Trudinger, §7.1, p. 145. *)
Local Lemma whole_lp (t : R) (f : X -> R) :
  1 <= t -> total_scalar_lp mu t%:E f -> (forall x, ~ U x -> f x = 0) ->
  total_scalar_lp nuT t%:E f.
Proof.
move=> ht hf h0.
have hUM := extension_domain_measurable.
have [hc _] := @gt_7_2_zero_extension_lp_isometry R T Leb hLeb t ht
  (U : set T) hUM f hf.
have e : total_scalar_cutoff (U : set T) f = f.
  apply: funext=> x; case: (pselect (U x))=> hx.
    by rewrite total_scalar_cutoff_on.
  by rewrite total_scalar_cutoff_off // h0.
have eT : nuT = Leb by apply: funext=> S; rewrite /measure_restrict setTI.
by rewrite eT -e.
Qed.

(** Source for [whole_locally_integrable]: a function in L^p(Omega),
    Omega of finite measure, vanishing outside Omega is locally
    integrable on R^n, §7.3, p. 149. *)
Local Lemma whole_locally_integrable (f : X -> R) :
  L p f -> (forall x, ~ U x -> f x = 0) -> @locally_integrable R n setT f.
Proof.
move=> hf h0.
have h1 := @gt_7_5_finite_mass_lone R T mu hMu p hp mass f hMass0 hMass hf.
exact: (@gt_7_22_lone_locally_integrable R n setT f (whole_lp (lexx 1) h1 h0)).
Qed.

(** Source for [lp_agreement]: L^p(Omega) membership depends only on
    the values on Omega, §7.1, p. 145. *)
Local Lemma lp_agreement (f g : X -> R) :
  L p f -> (forall x, U x -> f x = g x) -> L p g.
Proof.
move=> hf hE.
apply: (@total_scalar_lp_finite_equivalence R T mu hMu p g).2.
apply: (@measure_lp_function_almost_equal R T R^o NS GS mu hMu p _ _
  ((@total_scalar_lp_finite_equivalence R T mu hMu p _).1 hf)).
apply: (measure_almost_everywhere_mono hMu _
  (measure_restrict_almost_everywhere_set hLeb (U : set T)))=> x hx.
by exists (f x); split=> //=; rewrite hE.
Qed.

(** Source for [subset_integral_whole]: an integral over Omega of a
    function vanishing outside Omega is its integral over R^n, Federer
    2.4.10, p. 85. *)
Local Lemma subset_integral_whole (f : X -> R) a :
  (forall x, ~ U x -> f x = 0) -> Sub U f a -> Sub setT f a.
Proof.
move=> h0 hf.
have hi := (@real_subset_integral_total R T Leb (U : set T) f f a%:E
  (fun _ _ => erefl) h0).1 hf.
apply: (@real_subset_integral_total R T Leb setT f f a%:E
  (fun _ _ => erefl) _).2 hi.
by move=> x hx; exfalso; exact: hx.
Qed.

(** Source for [product_test_integral]: a function of L^p(Omega)
    times a test is summable, by Hölder's inequality (7.9), p. 146, as
    in the proof of (7.18), p. 150. *)
Local Lemma product_test_integral (f : X -> R) (theta : DT) :
  L p f -> exists c, Int (fun x => f x * tv theta x) c.
Proof.
move=> hf.
have hq : 1 < q := finite_conjugate_exponent_strict hp.
have hPair : is_lp_conjugate_pair p%:E q%:E by left; exists p.
have hPhi := @gt_7_24_smooth_test_lp R n U hU theta q (ltW hq).
have [c [hc _]] := @total_lp_pairing_integral_bound R T mu hMu p%:E q%:E
  f (tv theta) hPair hf hPhi.
by exists c.
Qed.

(** Source for [gt_7_5_cutoff_zero_extension]: (7.16) and (7.18),
    pp. 149–151, with §7.5, p. 153: zeta u, extended by zero outside
    Omega, lies in W^{1,p}(R^n), and its weak derivatives are the
    extensions by zero of zeta D_j u + u D_j zeta. Outside Omega the
    function zeta u already vanishes. *)
Theorem gt_7_5_cutoff_zero_extension (v : X -> R) (w : 'I_n -> X -> R) :
  L p v -> (forall j, Weak (oi j) v (w j) /\ L p (w j)) ->
  LT p (fun x => zeta x * v x) /\
  forall j,
    WeakT (oi j) (fun x => zeta x * v x)
      (total_scalar_cutoff U (fun x => zeta x * w j x + Dz x (ex j) * v x)) /\
    LT p (total_scalar_cutoff U (fun x => zeta x * w j x + Dz x (ex j) * v x)).
Proof.
move=> hv hw.
have hUM := extension_domain_measurable.
have [theta [hT0 hdT]] := @gt_7_5_cutoff_test R n U hU zeta Dz K hK hKU hZ
  hDz hZ0.
have [hLprod hWprod] := @gt_7_18_cutoff_product R n U hU p mass hp hMass0
  hMass zeta Dz K hK hKU hZ hDz hZ0 v w hv hw.
have hOutF x : ~ U x -> zeta x * v x = 0.
  by move=> hx; rewrite cutoff_outside // mul0r.
split; first exact: whole_lp (ltW hp) hLprod hOutF.
move=> j.
pose G x := zeta x * w j x + Dz x (ex j) * v x.
have hLG : L p (total_scalar_cutoff U G).
  apply: (lp_agreement (hWprod j).2)=> x hx.
  by rewrite total_scalar_cutoff_on.
have hOutG x : ~ U x -> total_scalar_cutoff U G x = 0.
  by move=> hx; rewrite total_scalar_cutoff_off.
split; last exact: whole_lp (ltW hp) hLG hOutG.
split.
- exact: whole_locally_integrable hLprod hOutF.
- exact: whole_locally_integrable hLG hOutG.
move=> phi.
have [Pphi [hPphi hPphiE]] := @gt_7_22_test_differential_field R n setT hT phi.
have hA : norm_class_all_orders GX GS U (tv1 phi).
  move=> m.
  exact: (@norm_class_open_restriction R X R^o NX NS GX GS setT U _ m
    (fun _ _ => Logic.I) hU (smooth_test_value_smooth hE1 phi m)).
have hDa : is_norm_class_one_field NX NS U (tv1 phi) Pphi.
  exact: (@norm_class_one_field_open_restriction R X R^o NX NS setT U _ _
    (fun _ _ => Logic.I) hU hPphi).
have [th1 [h1v h1d]] := @gt_7_18_smooth_coefficient_test_product R n U hU
  (tv1 phi) Pphi hA hDa theta.
have [th2 [h2v _]] := @gt_7_18_smooth_coefficient_test_product R n U hU
  (tv1 phi) Pphi hA hDa (Q (symmetric_monomial_tuple ex (oi j)) theta).
have [_ _ hTest] := (hw j).1.
have [b [hb1 hb2]] := hTest th1.
have [c hc] := product_test_integral th2 hv.
have hConv f z := @restricted_integral_zero_extension_iff R T Leb hLeb
  (U : set T) (real_total_integrand f) z%:E hUM.
have hSub := real_total_integral_subtract hMu ((hConv _ b).2 hb1) hc.
have hPlus := real_total_integral_add hMu ((hConv _ _).2 hb2) hc.
exists (b - c); split.
  apply: subset_integral_whole.
    by move=> x hx; rewrite cutoff_outside // !mul0r.
  apply: (@real_subset_integral_agreement R T Leb U _ _ _ _
    ((hConv _ _).1 hSub))=> x hx.
  rewrite (h1d j x hx) (h2v x hx) -(hPphiE j x) -(hT0 x).
  by ring.
have eSign : (-1)^+1 * b + c = (-1)^+1 * (b - c) by rewrite !expr1; ring.
rewrite eSign in hPlus.
apply: subset_integral_whole.
  by move=> x hx; rewrite total_scalar_cutoff_off // mul0r.
apply: (@real_subset_integral_agreement R T Leb U _ _ _ _
  ((hConv _ _).1 hPlus))=> x hx.
rewrite total_scalar_cutoff_on // /G (h1v x hx) (h2v x hx) -(hdT j x hx).
rewrite -(hT0 x).
by ring.
Qed.

Variable k : nat.
Local Notation Y := (R_n R k).

(** Source for [gt_7_5_cutoff_zero_extension_differential]: the weak
    differential of the extension by zero of zeta u, (7.18), p. 150:
    zeta Du + Dzeta . u on Omega and 0 outside. *)
Lemma gt_7_5_cutoff_zero_extension_differential (u : X -> Y)
    (Du : X -> Hom X Y) :
  exists DPsi : X -> Hom X Y,
    (forall x i j, U x ->
      DPsi x (ex i) j = zeta x * Du x (ex i) j + Dz x (ex i) * u x j) /\
    forall x, ~ U x -> DPsi x = 0.
Proof.
exists (fun x => if pselect (U x) is left _ then
  gt_7_5_cutoff_product_differential zeta Dz u Du x else 0); split.
  move=> x i j hx; case: pselect=> // _.
  exact: gt_7_5_cutoff_product_differentialE.
by move=> x hx; case: pselect.
Qed.

(** Source for [gt_7_5_vector_cutoff_zero_extension]: §7.5, p. 153,
    applied to [gt_7_5_cutoff_zero_extension] coordinatewise: for u in
    W^{1,p}(Omega, R^k), zeta u extended by zero lies in W^{1,p}(R^n, R^k),
    with weak differential zeta Du + Dzeta . u on Omega and 0 outside. *)
Theorem gt_7_5_vector_cutoff_zero_extension (u : X -> Y)
    (Du DPsi : X -> Hom X Y) :
  is_vector_sobolev_map hU p u Du ->
  (forall x i j, U x ->
    DPsi x (ex i) j = zeta x * Du x (ex i) j + Dz x (ex i) * u x j) ->
  (forall x, ~ U x -> DPsi x = 0) ->
  is_vector_sobolev_map hT p (fun x => zeta x *: u x) DPsi.
Proof.
move=> [hW hL] hIn hOut.
have ec j : vector_coordinate_function (fun x => zeta x *: u x) j =
    (fun x => zeta x * vector_coordinate_function u j x).
  by apply: funext=> x; rewrite /vector_coordinate_function ffunE.
have ed i j : vector_weak_partial DPsi i j = total_scalar_cutoff U
    (fun x => zeta x * vector_weak_partial Du i j x +
      Dz x (ex i) * vector_coordinate_function u j x).
  apply: funext=> x; rewrite /vector_weak_partial.
  case: (pselect (U x))=> hx.
    by rewrite total_scalar_cutoff_on // hIn.
  by rewrite total_scalar_cutoff_off // hOut // hom_zeroE ffunE.
have hExt j := gt_7_5_cutoff_zero_extension (hL j).1
  (fun i => conj (hW i j) ((hL j).2 i)).
split.
  move=> i j; rewrite ec ed.
  by have [_ hP] := hExt j; exact: (hP i).1.
move=> j; rewrite ec; split; first exact: (hExt j).1.
by move=> i; rewrite ed; have [_ hP] := hExt j; exact: (hP i).2.
Qed.
End CutoffZeroExtension.
