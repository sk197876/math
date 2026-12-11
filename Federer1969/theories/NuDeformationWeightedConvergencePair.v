(** Federer (1969), 4.2.26, pp. 427 and 431. Two weakly
    convergent variation sequences admit a common subsequence
    with convergent full weighted integrals at almost every
    cubical translation. Fatou and the exact averages of 4.2.7
    identify the lower limit of their sum. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric ExtendedRealOrderTopology ExtendedRealOrderLimit
  ExtendedRealPartial ExtendedLowerLimit TotalExtendedLowerLimit
  RealErrorOrderLimit FlatChainsModNuRealLimits PartialFunctionUP
  PartialFunctionBasic PartialZeroExtension PartialExtendedArithmetic
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralBounds MeasureIntegralUniqueness MeasureIntegralAddition
  MeasureIntegralGraphEquivalence MeasureFiniteUpperApproximant RadonMeasureUP
  EuclideanLebesgueDimensions CubicalRetractionSymmetry
  CubicalRetractionIntegralSimplex NuDeformationTranslationIntegral
  NuDeformationWeightedConvergenceApprox NuDeformationWeightedConvergenceOrder
  NuDeformationWeightedConvergenceFatou.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuDeformationWeightedConvergencePair.
Variable R : realType.
Variable n : nat.
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation A := (@cubical_unit_cube R n).
Local Notation W := (@nu_deformation_weighted_integral R n).
Local Notation total := partial_function_total.
Local Notation gate f := (fun x : E => if `[<A x>] then f x else 0%E).
Local Notation weightedMass d rho := ('C(n, d)%:R%:E * rho setT * Leb A)%E.

(** Source for [cube_weight_integral]: Federer 4.2.26, p. 431,
    integrate the kernel against the given variation. *)
Local Lemma cube_weight_integral (rho : set E -> \bar R) d :
  is_measure rho -> is_radon_measure rho -> (d <= n)%N ->
  is_measure_integral Leb (total (gate (W rho d))) (weightedMass d rho).
Proof.
move=> hm hr hd.
apply: (measure_integral_graph_equivalent _
  (nu_deformation_weighted_integral_average hm hr hd)) => x y.
rewrite partial_function_zero_extension_graph /=.
case: (asboolP (A x)) => hx.
  split; last by move=> hy; left.
  by case=> [[_ hy] //|[hn _]]; case: (hn hx).
split; last by move=> hy; right; split=> //; exact: esym hy.
by case=> [[hA _]|[_ ->]]; first case: (hx hA).
Qed.

(** Source for [paired_cube_weight_integral]: Federer 4.2.26, p. 431,
    integrate both normal-mass terms on the same cube. *)
Local Lemma paired_cube_weight_integral (rho sigma : set E -> \bar R) d p :
  is_measure rho -> is_radon_measure rho -> (d <= n)%N ->
  is_measure sigma -> is_radon_measure sigma -> (p <= n)%N ->
  is_measure_integral Leb (total (fun a : E =>
    (gate (W rho d) a + gate (W sigma p) a)%E))
    (weightedMass d rho + weightedMass p sigma)%E.
Proof.
move=> hm hr hd hS hSR hp.
have hI := cube_weight_integral hm hr hd.
have hJ := cube_weight_integral hS hSR hp.
have hC0 q : (0 <= 'C(n, q)%:R%:E :> \bar R)%E by rewrite lee_fin ler0n.
have hVol := measure_nonnegative hLeb A.
have hM0 := mule_ge0 (mule_ge0 (hC0 d) (measure_nonnegative hm setT)) hVol.
have hS0 := mule_ge0 (mule_ge0 (hC0 p) (measure_nonnegative hS setT)) hVol.
have eAdd : extended_add (weightedMass d rho) (weightedMass p sigma) =
    Some (weightedMass d rho + weightedMass p sigma)%E.
  by rewrite /extended_add (ge0_adde_def hM0 hS0).
have hAdd := @measure_integral_add R E Leb hLeb _ _ _ _ _ hI hJ eAdd.
apply: (measure_integral_graph_equivalent _ hAdd) => x z.
rewrite partial_extended_function_add_graph /=.
pose a := gate (W rho d) x.
pose b := gate (W sigma p) x.
have ha : (0 <= a)%E.
  rewrite /a; case: ifP=> // _.
  exact: (@nu_deformation_weighted_integral_laws R n rho d x hm hr).2.
have hb : (0 <= b)%E.
  rewrite /b; case: ifP=> // _.
  exact: (@nu_deformation_weighted_integral_laws R n sigma p x hS hSR).2.
have e : extended_add a b = Some (a + b)%E.
  by rewrite /extended_add ge0_adde_def.
change ((exists a' b', a = a' /\ b = b' /\ extended_add a' b' = Some z) <->
  (a + b)%E = z).
split; first by move=> [a' [b' [<- [<-]]]]; rewrite e=> -[].
move=> <-; by exists a, b.
Qed.

(** Source for [cube_weight_mass_finite]: Federer 4.2.26, p. 431,
    finite variation bounds the averaged weighted integral. *)
Local Lemma cube_weight_mass_finite (rho : set E -> \bar R) d :
  is_measure rho -> (rho setT < +oo)%E ->
  weightedMass d rho = (('C(n, d)%:R * (2 ^+ n)%:R) * fine (rho setT))%:E.
Proof.
move=> hm hF.
have hM : rho setT \is a fin_num.
  by rewrite (ge0_fin_numE (measure_nonnegative hm setT)).
rewrite -(fineK hM) (@cubical_unit_cube_measure R n) -!EFinM.
by rewrite -mulrA [fine (rho setT) * _]mulrC mulrA.
Qed.

(** Source for [nu_deformation_weighted_pair_almost]: the exact
    common-subsequence comparison for 4.2.26, p. 431. The two
    ordinary variations are allowed to depend on the same
    approximation index in different degrees. Their full
    weights converge to the two modular weights at almost
    every translation in the deformation cube. *)
Theorem nu_deformation_weighted_pair_almost (K : set E) (hK : compact K)
    (rho sigma : nat -> set E -> \bar R) (mu nu : set E -> \bar R) d p :
  (d <= n)%N -> (p <= n)%N ->
  (forall i, is_measure (rho i) /\ is_radon_measure (rho i) /\
    (rho i setT < +oo)%E) ->
  (forall i, is_measure (sigma i) /\ is_radon_measure (sigma i) /\
    (sigma i setT < +oo)%E) ->
  is_measure mu -> is_radon_measure mu -> (mu setT < +oo)%E ->
  is_measure nu -> is_radon_measure nu -> (nu setT < +oo)%E ->
  measure_almost_everywhere mu K -> measure_almost_everywhere nu K ->
  @nu_deformation_compact_measure_limit R n rho mu ->
  @nu_deformation_compact_measure_limit R n sigma nu ->
  extended_order_limit (fun i => rho i setT) (mu setT) ->
  extended_order_limit (fun i => sigma i setT) (nu setT) ->
  measure_almost_everywhere_on Leb A [set a |
    (W mu d a < +oo)%E /\ (W nu p a < +oo)%E /\
    exists phi : nat -> nat,
      (forall i, (phi i < phi i.+1)%N) /\
      (forall i, (W (rho (phi i)) d a < +oo)%E /\
        (W (sigma (phi i)) p a < +oo)%E) /\
      extended_order_limit (fun i => W (rho (phi i)) d a) (W mu d a) /\
      extended_order_limit (fun i => W (sigma (phi i)) p a) (W nu p a)].
Proof.
move=> hd hp hR hS hm hr hMF hn hnr hNF hKmu hKnu hWeakR hWeakS hLimitR hLimitS.
pose f i x := (gate (W (rho i) d) x + gate (W (sigma i) p) x)%E.
pose g x := (gate (W mu d) x + gate (W nu p) x)%E.
pose a i := (weightedMass d (rho i) + weightedMass p (sigma i))%E.
pose c q : R := 'C(n, q)%:R * (2 ^+ n)%:R.
pose b := c d * fine (mu setT) + c p * fine (nu setT).
have hI i : is_measure_integral Leb (total (f i)) (a i).
  exact: (paired_cube_weight_integral (hR i).1 (hR i).2.1 hd
    (hS i).1 (hS i).2.1 hp).
have hJ : is_measure_integral Leb (total g) b%:E.
  rewrite /b EFinD -(cube_weight_mass_finite d hm hMF)
    -(cube_weight_mass_finite p hn hNF).
  exact: (paired_cube_weight_integral hm hr hd hn hnr hp).
have hMassE (xi : set E -> \bar R) : is_measure xi -> (xi setT < +oo)%E ->
    xi setT = (fine (xi setT))%:E.
  move=> hx hf.
  have hNum : xi setT \is a fin_num.
    by rewrite (ge0_fin_numE (measure_nonnegative hx setT)).
  exact: esym (fineK hNum).
have hLimit : extended_order_limit a b%:E.
  have eA : a = fun i => (c d * fine (rho i setT) +
      c p * fine (sigma i setT))%:E.
    apply: funext=> i; rewrite /a EFinD.
    by rewrite (cube_weight_mass_finite d (hR i).1 (hR i).2.2)
      (cube_weight_mass_finite p (hS i).1 (hS i).2.2).
  have eR : (fun i => rho i setT) = (fun i => (fine (rho i setT))%:E).
    apply: funext=> i; exact: hMassE (rho i) (hR i).1 (hR i).2.2.
  have eS : (fun i => sigma i setT) = (fun i => (fine (sigma i setT))%:E).
    apply: funext=> i; exact: hMassE (sigma i) (hS i).1 (hS i).2.2.
  rewrite eR (hMassE mu hm hMF) in hLimitR.
  rewrite eS (hMassE nu hn hNF) in hLimitS.
  rewrite eA /b; apply: real_error_extended_order_limit.
  have hR' := nu_eps_scale (c d)
    (fun e he => @extended_finite_order_limit_error R _ _ e hLimitR he).
  have hS' := nu_eps_scale (c p)
    (fun e he => @extended_finite_order_limit_error R _ _ e hLimitS he).
  exact: nu_eps_add hR' hS'.
have hW0 xi q x : is_measure xi -> is_radon_measure xi -> (0 <= W xi q x)%E.
  move=> hx hxr.
  exact: (@nu_deformation_weighted_integral_laws R n xi q x hx hxr).2.
have hGate0 xi q x : is_measure xi -> is_radon_measure xi ->
    (0 <= gate (W xi q) x)%E.
  move=> hx hxr; case: ifP=> // _; exact: hW0 _ _ _ hx hxr.
have hF0 i x : (0 <= f i x)%E.
  exact: adde_ge0 (hGate0 _ _ _ (hR i).1 (hR i).2.1)
    (hGate0 _ _ _ (hS i).1 (hS i).2.1).
have hG0 x : (0 <= g x)%E.
  exact: adde_ge0 (hGate0 _ _ _ hm hr) (hGate0 _ _ _ hn hnr).
have hGf : (measure_upper_integral Leb (total g) < +oo)%E.
  by rewrite (measure_upper_integral_unique
    (measure_upper_integral_specification _ _) hJ.2.1) ltry.
have hGF := finite_upper_integral_below_infinity_almost hLeb hGf.
have hBounds x : A x -> (g x < +oo)%E ->
    (W mu d x < +oo)%E /\ (W nu p x < +oo)%E.
  move=> hx; rewrite /g asboolT // => hf.
  split; apply: le_lt_trans _ hf.
    exact: (leeDl _ (hW0 _ _ _ hn hnr)).
  exact: (leeDr _ (hW0 _ _ _ hm hr)).
have hGOn x : A x -> g x = (W mu d x + W nu p x)%E.
  by move=> hx; rewrite /g asboolT.
have hFOn x : A x -> (fun i => f i x) =
    (fun i => (W (rho i) d x + W (sigma i) p x)%E).
  by move=> hx; apply: funext=> i; rewrite /f asboolT.
have hRL x : (W mu d x < +oo)%E ->
    (W mu d x <= extended_lower_limit (fun i => W (rho i) d x))%E.
  exact: (@nu_deformation_weighted_integral_lower_limit R n K hK
    rho mu d x (fun i => conj (hR i).1 (hR i).2.1) hm hr hKmu hWeakR).
have hSL x : (W nu p x < +oo)%E ->
    (W nu p x <= extended_lower_limit (fun i => W (sigma i) p x))%E.
  exact: (@nu_deformation_weighted_integral_lower_limit R n K hK
    sigma nu p x (fun i => conj (hS i).1 (hS i).2.1) hn hnr hKnu hWeakS).
have hValue xi q x : is_measure xi -> is_radon_measure xi ->
    (W xi q x < +oo)%E -> W xi q x = (fine (W xi q x))%:E.
  move=> hx hxr hFin.
  have hNum : W xi q x \is a fin_num.
    by rewrite (ge0_fin_numE (hW0 _ _ _ hx hxr)).
  exact: esym (fineK hNum).
have hLower : measure_almost_everywhere Leb
    [set x | (g x <= total_extended_lower_limit f x)%E].
  apply: (measure_almost_everywhere_mono hLeb _ hGF)=> x [r [hrx hrf]].
  have hFinite : (g x < +oo)%E by rewrite (hrx : g x = r).
  case: (pselect (A x))=> hx; last first.
    rewrite /= /g asboolF // add0e.
    exact: total_extended_lower_limit_nonnegative hF0.
  have [h1 h2] := hBounds x hx hFinite.
  have hMu := hValue _ _ _ hm hr h1.
  have hNu := hValue _ _ _ hn hnr h2.
  have h1' := hRL x h1; have h2' := hSL x h2.
  rewrite hMu in h1'; rewrite hNu in h2'.
  rewrite /= (hGOn x hx) hMu hNu -EFinD /total_extended_lower_limit.
  rewrite (hFOn x hx).
  exact: nu_deformation_add_lower_limits h1' h2'.
have hEq := nu_deformation_fatou_equality_almost hLeb
  hF0 hG0 hI hJ hLimit hLower.
apply/measure_almost_everywhere_on_implication.
apply: (measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hGF hEq)) => x [[r [hrx hrf]] eG] hx.
have hFinite : (g x < +oo)%E by rewrite (hrx : g x = r).
have [h1 h2] := hBounds x hx hFinite.
have hMu := hValue _ _ _ hm hr h1.
have hNu := hValue _ _ _ hn hnr h2.
have h1' := hRL x h1; have h2' := hSL x h2.
rewrite hMu in h1'; rewrite hNu in h2'.
have eSum : extended_lower_limit (fun i => (W (rho i) d x + W (sigma i) p x)%E)
    = (fine (W mu d x) + fine (W nu p x))%:E.
  move: eG; rewrite /= (hGOn x hx) hMu hNu -EFinD /total_extended_lower_limit.
  by rewrite (hFOn x hx) => <-.
split=> //; split=> //.
rewrite hMu hNu.
apply: (nu_deformation_paired_weight_subsequence _ h1' h2' eSum) => i.
split; [exact: hW0 _ _ _ (hR i).1 (hR i).2.1|].
exact: hW0 _ _ _ (hS i).1 (hS i).2.1.
Qed.
End NuDeformationWeightedConvergencePair.
