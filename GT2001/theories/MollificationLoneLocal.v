(** Gilbarg and Trudinger (2001), Lemma 7.2, p. 148, for p = 1: the
    regularisations u_h of (7.13) of a locally integrable function u
    converge to u in L1_loc(Omega). As at the end of the printed proof,
    u is extended by zero outside a compact neighbourhood of the given
    compact set and the whole-space result of
    MollificationLoneRegularisation.v is applied. The consequence
    used in Kolasiński (2026), 3.6: a locally integrable function
    whose regularisations vanish on each compact subset for small h
    vanishes almost everywhere. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP FiniteCoordinates EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext TopologicalBorel LocalUniquenessExample
  SmoothCompactSet SmoothCompactOpenTubeClosure MetricOpenThickening
  SmoothCompactExhaustionUP SmoothCompactExhaustionSealed
  SmoothingKernelSealed SmoothingDilationSealed SmoothingDilationNonzeroRadius
  SmoothingKernelUP SmoothingDilationUP SmoothingConvolutionUP
  ScalarVectorIntegralIdentification
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureAlmostOnCover MeasureIntegralUP MeasureIntegralUniqueness
  MeasureSubsetIntegral MeasureNonnegativeZero MeasureNonnegativeIntegral
  RestrictedIntegralIdentity
  RealSubsetIntegralGraph RealSubsetIntegralAgreement SummableRealFunctionUP
  PartialFunctionUP PartialFunctionBasic RealTotalCharacteristicBounds
  TotalScalarLpUP TotalScalarLpLattice TotalScalarLpFiniteSeminorm
  TotalScalarCutoff TotalScalarPairing TotalLoneSummability
  RestrictedTotalLone ExtendedRealOrderTopology ExtendedRealOrderLimit
  RealErrorOrderLimit.
From GT2001 Require Import WeakDerivative LocalMollification
  MollificationLpRestriction MollificationLoneRegularisation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LoneLocal.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation phi := (@SmoothingKernel.value R n).
Local Notation psi := (@SmoothingDilation.value R n phi).
Local Notation hk0 := (@SmoothingKernel.laws R n).
Local Notation hkD := (@SmoothingDilation.laws R n phi).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation V h := (@gt_7_3_interior_domain R n U h).
Local Notation SubInt A f a :=
  (is_measure_subset_integral Leb (A : set T) (real_total_integrand f) a%:E).

(** Source for [gt_7_3_compact_interior_margin]: a compact subset of
    Omega lies in the domain where u_h is defined for all small h,
    §7.2, p. 147 (“provided h < dist(x, dOmega)”). *)
Lemma gt_7_3_compact_interior_margin (K : set XT) :
  compact K -> K `<=` U ->
  exists r : R, 0 < r /\ forall h, h < r -> forall x, K x -> V h x.
Proof.
move=> hK hKU.
have [r0 [hr0 hTube]] := @smooth_compact_open_tube_closure R X NX GX n
  (@coordinate_basis R n) (@coordinate_basisP R n) U hU
  (@Build_smooth_compact_set R X NX GX U K hKU hK).
have [_ hCU] := hTube r0 hr0 (lexx r0).
exists r0; split=> // h hh x hx.
exists ((h+r0)/2); split; first lra.
move=> y hy; apply: hCU; apply: subset_closure; exists x=> //.
change (NX (x-y) < r0); rewrite (real_seminorm_subtract GX.1 x y).
lra.
Qed.

(** Source for [gt_7_2_mollification_lone_local]: Lemma 7.2, p. 148,
    for p = 1. On a compact subset K of Omega the regularisations
    u_h of (7.13) converge to u in L1(K). The input is the function
    u extended by zero outside the closure of a neighbourhood of K
    with compact closure in Omega. *)
Theorem gt_7_2_mollification_lone_local (u : X -> R) (K : set XT)
    (g : R -> X -> R) (r : R) :
  @locally_integrable R n U u -> compact K -> K `<=` U -> 0 < r ->
  (forall h, 0 < h -> h < r -> forall x, K x ->
    SubInt U (fun z => u z * psi h (x-z)) (g h x)) ->
  forall eps, 0 < eps -> exists delta, 0 < delta /\
    forall h, 0 < h -> h < delta ->
      exists d : R, SubInt K (fun x => `|g h x - u x|) d /\ d < eps.
Proof.
move=> [_ hus] hK hKU hr hg eps he.
pose KS := @Build_smooth_compact_set R X NX GX U K hKU hK.
have [r0 [hr0 hTube]] := @smooth_compact_open_tube_closure R X NX GX n
  (@coordinate_basis R n) (@coordinate_basisP R n) U hU KS.
have [hCc hCU] := hTube r0 hr0 (lexx r0).
pose Cl := @closure XT (@metric_open_thickening R XT K r0).
change (compact Cl) in hCc; change (Cl `<=` U) in hCU.
have hNear x y : K x -> NX (y-x) < r0 -> Cl y.
  move=> hx hy; apply: subset_closure; exists x=> //.
  by change (NX (x-y) < r0); rewrite (real_seminorm_subtract GX.1 x y).
have hClm : measure_measurable Leb (Cl : set T).
  apply: euclidean_distribution_measure_borel.
  exact: closed_borel_set (compact_closed (@metric_hausdorff R XT) hCc).
have hKm : measure_measurable Leb (K : set T).
  apply: euclidean_distribution_measure_borel.
  exact: closed_borel_set (compact_closed (@metric_hausdorff R XT) hK).
pose F := total_scalar_cutoff (Cl : set T) u.
have hFL : total_scalar_lp Leb 1%:E F.
  apply: (@restricted_total_lone_cutoff_iff R T Leb hm (Cl : set T) u hClm).1.
  apply: (@summable_real_total_lone R T _
    (measure_restrict_is_measure hm (Cl : set T)) u).
  exact: hus Cl hCc hCU.
have [G hG] := @gt_7_13_smoothing_family_lone R n phi psi hk0 hkD F hFL.
have [delta [hd hConv]] := @gt_7_2_mollification_lone_converges R n phi psi
  hk0 hkD F G hFL (fun h hh => (hG h hh).1) eps he.
exists (Num.min delta (Num.min r0 r)).
split; first by rewrite !lt_min hd hr0 hr.
move=> h hh; rewrite !lt_min=> /and3P [hhd hhr0 hhr].
have hGx x : K x -> G h x = g h x.
  move=> hx.
  have hi := @scalar_vector_integral_identification R T Leb _ _
    ((hG h hh).1 x).
  have hUi : SubInt U (fun z => u z * psi h (x-z)) (G h x).
    apply: (@real_subset_integral_total R T Leb U (fun z => u z * psi h (x-z))
      (fun z => psi h (x-z) * F z) (G h x)%:E _ _).2 hi.
    - move=> z hz; case: (pselect (Cl z))=> hzC.
        by rewrite /F total_scalar_cutoff_on // mulrC.
      have hfar : h < NX (x-z).
        rewrite ltNge; apply/negP=> hle; apply: hzC; apply: (hNear x z hx).
        rewrite (real_seminorm_subtract GX.1 z x); lra.
      by rewrite (@smoothing_dilation_zero_beyond_radius R n phi psi hk0 hkD
        h hh _ hfar) mul0r mulr0.
    - move=> z hz.
      have hzC : ~ Cl z by move=> hc; exact: hz (hCU z hc).
      by rewrite /F total_scalar_cutoff_off // mulr0.
  exact: EFin_inj (measure_integral_unique hUi (hg h hh hhr x hx)).
have hFK x : K x -> F x = u x.
  move=> hx; rewrite /F total_scalar_cutoff_on //.
  by apply: (hNear x x hx); rewrite subrr inner_norm0.
have [hGL hN] := hConv h hh hhd.
pose e x := G h x - F x.
have heL : total_scalar_lp Leb 1%:E e :=
  @total_scalar_lp_subtract R T Leb hm 1%:E _ _ hGL hFL.
have [heK hNK] := @gt_7_2_restriction_lp_bound R T Leb hm 1 (lexx 1)
  (K : set T) hKm e heL.
have hI := @total_scalar_lone_absolute_integral R T _
  (measure_restrict_is_measure hm (K : set T)) e heK.
have hJ := (@restricted_integral_zero_extension_iff R T Leb hm (K : set T)
  _ _ hKm).1 hI.
exists (finite_total_scalar_lp_norm (measure_restrict Leb (K : set T)) 1%:E e).
split; last exact: le_lt_trans hNK hN.
apply: (@real_subset_integral_agreement R T Leb (K : set T)
  (fun x => `|e x|)) hJ.
by move=> x hx; rewrite /e hGx // hFK.
Qed.

(** Source for [gt_7_2_mollification_lone_sequence]: Lemma 7.2,
    p. 148, for p = 1, along a sequence of radii h_m tending to zero, as
    used in the proof of Lemma 7.5, p. 151. The bound r1 on the radii
    depends only on K, and every u_{h_m} - u is integrable on K. *)
Theorem gt_7_2_mollification_lone_sequence (K : set XT) :
  compact K -> K `<=` U ->
  exists r1 : R, 0 < r1 /\
  forall (u : X -> R) (g : nat -> X -> R) (s : nat -> R),
    @locally_integrable R n U u ->
    (forall m, 0 < s m /\ s m < r1) ->
    (forall eps, 0 < eps -> exists N, forall m, (N <= m)%N -> s m < eps) ->
    (forall m x, K x -> SubInt U (fun z => u z * psi (s m) (x-z)) (g m x)) ->
    exists d : nat -> R,
      (forall m, SubInt K (fun x => `|g m x - u x|) (d m)) /\
      extended_order_limit (fun m => (d m)%:E) 0.
Proof.
move=> hK hKU.
pose KS := @Build_smooth_compact_set R X NX GX U K hKU hK.
have [r0 [hr0 hTube]] := @smooth_compact_open_tube_closure R X NX GX n
  (@coordinate_basis R n) (@coordinate_basisP R n) U hU KS.
have [hCc hCU] := hTube r0 hr0 (lexx r0).
pose Cl := @closure XT (@metric_open_thickening R XT K r0).
change (compact Cl) in hCc; change (Cl `<=` U) in hCU.
have hNear x y : K x -> NX (y-x) < r0 -> Cl y.
  move=> hx hy; apply: subset_closure; exists x=> //.
  by change (NX (x-y) < r0); rewrite (real_seminorm_subtract GX.1 x y).
have hClm : measure_measurable Leb (Cl : set T).
  apply: euclidean_distribution_measure_borel.
  exact: closed_borel_set (compact_closed (@metric_hausdorff R XT) hCc).
have hKm : measure_measurable Leb (K : set T).
  apply: euclidean_distribution_measure_borel.
  exact: closed_borel_set (compact_closed (@metric_hausdorff R XT) hK).
pose nu := measure_restrict Leb (K : set T).
have hn : is_measure nu := measure_restrict_is_measure hm (K : set T).
exists r0; split=> // u g s [_ hus] hs hsLim hg.
pose F := total_scalar_cutoff (Cl : set T) u.
have hFL : total_scalar_lp Leb 1%:E F.
  apply: (@restricted_total_lone_cutoff_iff R T Leb hm (Cl : set T) u hClm).1.
  apply: (@summable_real_total_lone R T _
    (measure_restrict_is_measure hm (Cl : set T)) u).
  exact: hus Cl hCc hCU.
have [G hG] := @gt_7_13_smoothing_family_lone R n phi psi hk0 hkD F hFL.
have hGx m x : K x -> G (s m) x = g m x.
  move=> hx; have [hsm hsr] := hs m.
  have hi := @scalar_vector_integral_identification R T Leb _ _
    ((hG (s m) hsm).1 x).
  have hUi : SubInt U (fun z => u z * psi (s m) (x-z)) (G (s m) x).
    apply: (@real_subset_integral_total R T Leb U
      (fun z => u z * psi (s m) (x-z)) (fun z => psi (s m) (x-z) * F z)
      (G (s m) x)%:E _ _).2 hi.
    - move=> z hz; case: (pselect (Cl z))=> hzC.
        by rewrite /F total_scalar_cutoff_on // mulrC.
      have hfar : s m < NX (x-z).
        rewrite ltNge; apply/negP=> hle; apply: hzC; apply: (hNear x z hx).
        rewrite (real_seminorm_subtract GX.1 z x); lra.
      by rewrite (@smoothing_dilation_zero_beyond_radius R n phi psi hk0 hkD
        (s m) hsm _ hfar) mul0r mulr0.
    - move=> z hz.
      have hzC : ~ Cl z by move=> hc; exact: hz (hCU z hc).
      by rewrite /F total_scalar_cutoff_off // mulr0.
  exact: EFin_inj (measure_integral_unique hUi (hg m x hx)).
have hFK x : K x -> F x = u x.
  move=> hx; rewrite /F total_scalar_cutoff_on //.
  by apply: (hNear x x hx); rewrite subrr inner_norm0.
pose e m x := G (s m) x - F x.
have heL m : total_scalar_lp Leb 1%:E (e m).
  exact: (@total_scalar_lp_subtract R T Leb hm 1%:E _ _
    (hG (s m) (hs m).1).2.1 hFL).
have hRes m := @gt_7_2_restriction_lp_bound R T Leb hm 1 (lexx 1)
  (K : set T) hKm (e m) (heL m).
pose d m := finite_total_scalar_lp_norm nu 1%:E (e m).
have hI m : is_measure_integral nu (real_total_integrand (fun x => `|e m x|))
    (d m)%:E.
  exact: (@total_scalar_lone_absolute_integral R T nu hn (e m) (hRes m).1).
have hd0 m : 0 <= d m.
  have hPos := @real_total_nonnegative_almost R T nu hn (fun x => `|e m x|)
    (fun x => normr_ge0 (e m x)).
  have [hJ hJ0] := @nonnegative_measurable_function_integral R T nu hn _
    (hI m).1 hPos.
  by move: hJ0; rewrite (measure_integral_unique hJ (hI m)) lee_fin.
exists d; split.
  move=> m.
  have hJ := (@restricted_integral_zero_extension_iff R T Leb hm (K : set T)
    _ _ hKm).1 (hI m).
  apply: (@real_subset_integral_agreement R T Leb (K : set T)
    (fun x => `|e m x|)) hJ.
  by move=> x hx; rewrite /e hGx // hFK.
apply: real_error_extended_order_limit=> eps he.
have [delta [hd hConv]] := @gt_7_2_mollification_lone_converges R n phi psi
  hk0 hkD F G hFL (fun h hh => (hG h hh).1) eps he.
have [N hN] := hsLim delta hd.
exists N=> m hm'.
have [_ hNorm] := hConv (s m) (hs m).1 (hN m hm').
rewrite subr0 ger0_norm //.
exact: le_lt_trans (hRes m).2 hNorm.
Qed.

(** Source for [gt_7_2_lone_regularisations_vanish_compact]: the
    consequence of Lemma 7.2 used in Kolasiński (2026), 3.6. If the
    regularisations of u vanish on the compact set K for small h, then
    u vanishes almost everywhere on K. *)
Theorem gt_7_2_lone_regularisations_vanish_compact (u : X -> R)
    (K : set XT) :
  @locally_integrable R n U u -> compact K -> K `<=` U ->
  (exists delta, 0 < delta /\ forall h, 0 < h -> h < delta ->
    forall x, K x -> SubInt U (fun z => u z * psi h (x-z)) 0) ->
  measure_almost_everywhere_on Leb (K : set T) [set x | u x = 0].
Proof.
move=> hu hK hKU [delta [hd hZero]].
have hL := @gt_7_2_mollification_lone_local u K (fun _ _ => 0) delta hu hK
  hKU hd hZero.
have hKm : measure_measurable Leb (K : set T).
  apply: euclidean_distribution_measure_borel.
  exact: closed_borel_set (compact_closed (@metric_hausdorff R XT) hK).
pose nu := measure_restrict Leb (K : set T).
have hn : is_measure nu := measure_restrict_is_measure hm (K : set T).
have huK : total_scalar_lp nu 1%:E u.
  exact: (@summable_real_total_lone R T nu hn u (hu.2 K hK hKU)).
pose a := finite_total_scalar_lp_norm nu 1%:E u.
have hA : is_measure_integral nu (real_total_integrand (fun x => `|u x|)) a%:E.
  exact: (@total_scalar_lone_absolute_integral R T nu hn u huK).
have ha0 : 0 <= a.
  have hPos := @real_total_nonnegative_almost R T nu hn (fun x => `|u x|)
    (fun x => normr_ge0 (u x)).
  have [hI hI0] := @nonnegative_measurable_function_integral R T nu hn _
    hA.1 hPos.
  by move: hI0; rewrite (measure_integral_unique hI hA) lee_fin.
have hSmall eps : 0 < eps -> a < eps.
  move=> he.
  have [d0 [hd0 hNear]] := hL eps he.
  have hh : 0 < d0/2 by rewrite divr_gt0.
  have hlt : d0/2 < d0 by lra.
  have [d [hD hdE]] := hNear (d0/2) hh hlt.
  have hD' : SubInt K (fun x => `|u x|) d.
    apply: (@real_subset_integral_agreement R T Leb (K : set T)
      (fun x => `|0 - u x|)) hD.
    by move=> x _; rewrite sub0r normrN.
  have hDn := (@restricted_integral_zero_extension_iff R T Leb hm (K : set T)
    _ _ hKm).2 hD'.
  by rewrite (EFin_inj (measure_integral_unique hA hDn)).
have ha : a = 0.
  apply/eqP; rewrite eq_le ha0 andbT leNgt; apply/negP=> hpos.
  by have := hSmall a hpos; rewrite ltxx.
rewrite ha in hA.
have hPos := @real_total_nonnegative_almost R T nu hn (fun x => `|u x|)
  (fun x => normr_ge0 (u x)).
have hAE := @nonnegative_integral_zero_almost_equal R T nu hn _ hA hPos.
apply: (@measure_null_subset R T Leb hm _ (K `&` ~` (partial_function_agreement
  (real_total_integrand (fun x => `|u x|))
  (partial_function_total (fun _ : T => (0 : extended_real_line R)))))).
- move=> x [hx hux]; split=> // [[z [hz1 hz2]]]; apply: hux.
  have e1 := (real_total_integrand_graph _ _ _).1 hz1.
  have e2 : (0 : extended_real_line R) = z := hz2.
  have e3 : (`|u x|)%:E = 0%:E by rewrite e1 -e2.
  by apply/eqP; rewrite -normr_eq0; apply/eqP; exact: EFin_inj e3.
- exact: hAE.
Qed.

(** Source for [gt_7_2_lone_regularisations_vanish]: the consequence
    of Lemma 7.2 used in Kolasiński (2026), 3.6. If the
    regularisations of u vanish on each compact subset of Omega for
    small h, then u vanishes almost everywhere on Omega. *)
Theorem gt_7_2_lone_regularisations_vanish (u : X -> R) :
  @locally_integrable R n U u ->
  (forall K : set XT, compact K -> K `<=` U ->
    exists delta, 0 < delta /\ forall h, 0 < h -> h < delta ->
      forall x, K x -> SubInt U (fun z => u z * psi h (x-z)) 0) ->
  measure_almost_everywhere_on Leb (U : set T) [set x | u x = 0].
Proof.
move=> hu hVanish.
pose K := @SmoothCompactExhaustion.value R X NX GX n (@coordinate_basis R n)
  (@coordinate_basisP R n) U hU.
have hK := @SmoothCompactExhaustion.laws R X NX GX n (@coordinate_basis R n)
  (@coordinate_basisP R n) U hU.
have hCover : Leb ((U : set T) `\`
    (\bigcup_(i in setT) (smooth_compact_carrier (K i) : set T))) = 0%E.
  have e : ((U : set T) `\`
      (\bigcup_(i in setT) (smooth_compact_carrier (K i) : set T))) = set0.
    apply/seteqP; split=> // x [hx hNot].
    have [i [W [_ [hXW hWK]]]] := smooth_compact_exhaustion_neighbourhood hK
      (smooth_compact_singleton GX hx).
    by exfalso; apply: hNot; exists i=> //; exact: (@hWK x (@hXW x erefl)).
  by rewrite e (measure_empty hm).
apply: (@measure_almost_on_countable_cover R T nat Leb U setT
  (fun i => smooth_compact_carrier (K i)) _ hm (countableP _) hCover)=> i _.
have hKi := smooth_compact_is_compact (K i).
have hKiU := smooth_compact_in_domain (K i).
exact: (@gt_7_2_lone_regularisations_vanish_compact u _ hu hKi hKiU
  (hVanish _ hKi hKiU)).
Qed.
End LoneLocal.
