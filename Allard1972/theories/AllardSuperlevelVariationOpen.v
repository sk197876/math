(** Allard (1972), 4.10(1), pp. 441–442; blueprint al:4.10(1)
    (sections2to5.tex), for a varifold V in an open subset W of R^n, by
    localisation from the case W = R^n ([allard_4_10_1]).

    Representation, as in [AllardSliceVariationStatement]. A varifold V in
    W is a Radon measure on pi^{-1}[W] ⊆ G_k(R^n); ‖δV‖ is
    [allard_local_total_first_variation]. For a test field g with compact
    support in W, δV(g) is δ(V_C)(g), where V_C is the compact cut
    [allard_local_base_cut] of V over a compact set C ⊆ W with
    spt g ⊆ interior C; by 4.2 the value does not depend on C. The
    function η with the property 4.3(2) is given as a hypothesis:
    δV(g) = ∫ g(x) • η(x) d‖δV‖ x for every such g and C. The function f is
    a real function on R^n continuous at the points of W, smooth on an open
    set O ⊆ W containing spt ‖V‖ ∩ {x : f(x) = r} ∩ spt g; the conclusion
    is that of [allard_4_10_1], with δ(V ⌞ {(x, S) : r < f(x)})(g) computed
    over a fixed compact C ⊆ W with spt g ⊆ interior C, and with the
    integrals over {(x, S) : r < f(x) < r + h} taken with respect to V
    regarded as a measure over G_k(R^n). The local varifold property of
    V ⌞ {(x, S) : r < f(x)} is part of the conclusion.

    Proof. The radial localisation [allard_radial_local_varifold] gives a
    varifold W' in R^n with ‖δW'‖ a Radon measure, equal to V and with
    ‖δW'‖ = ‖δV‖ over an open set H with C ⊆ H ⊆ W; a cut-off χ equal to 1
    near C makes χ f continuous on R^n; [slice_superlevel_identity] applies
    to W' and χ f, and its terms equal those for V and f by 4.2 and since g
    vanishes off C. The open sets are measurable for ‖δV‖
    ([slice_local_variation_measurable]). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm HilbertFormCompactness Hom RealNormUP RealMetricBackground MetricSubsetBackground
  NormDifferentialUP NormDifferentialLocal NormRegularity NormRegularityOperations
  DifferentialGradientUP MeasureUP MeasureBasic MeasureSplit MeasureSupport
  MeasureRestriction MeasurePushforward PushforwardMeasurableSets MeasureIntegralUP
  MeasureSubsetIntegral RealSubsetIntegralGraph TopologicalBorel BorelRegularMeasureUP
  RadonMeasureUP RadonBorelRegularity ExtendedRealBoundsUP MeasureFamilySupremum
  MeasureFamilySupremumUP PartialFunctionUP Bilinear InnerProductUP SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRadonMeasures
  AllardFirstVariation AllardFirstVariationFunctional AllardFirstVariationLocality
  AllardLocalVarifolds AllardLocalFirstVariation AllardLocalVarifoldRestriction
  AllardLocalIntegralAgreement AllardRadialSmoothLocalisation AllardRadialLocalVarifold
  AllardZeroSetTangencyOpen AllardSliceVariationStatement AllardSuperlevelVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SuperlevelVariationOpen.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation hN := (inner_norm_real_norm P).
Local Notation hAbs := (scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation S := (real_line_metric R).
Local Notation dot := (@euclidean_inner_product R n).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation rt := real_total_integrand.
Local Notation spt g := (closure [set y : X | g y <> 0]).
Variable W : set X.
Local Notation GW := (@metric_subset R GB (pi @^-1` W)).
Local Notation ambient V := (@allard_local_to_ambient R n k W V).
Local Notation variation V := (@allard_local_total_first_variation R n k W V).
Local Notation cut V C := (@allard_local_base_cut R n k W V C).

(** Source for [slice_first_variation_locality]: Allard 4.2, p. 435
    ([allard_first_variation_test_locality]), for a test field without the
    bound |g| ≤ 1. Supporting lemma. *)
Lemma slice_first_variation_locality (Z Z' : set GB -> \bar R) (G : set X)
    (g : E -> E) (Dg : E -> Hom E E) :
  is_varifold Z -> is_varifold Z' -> open G ->
  (forall A, A `<=` pi @^-1` G -> Z A = Z' A) ->
  is_first_variation_test_field setT g Dg -> spt g `<=` G ->
  first_variation Z Dg = first_variation Z' Dg.
Proof.
move=> is_Z is_Z' open_G same test_g spt_g.
have [M [positive_M bound_M]] := test_field_bounded test_g.
have nonzero : M^-1 != 0 by rewrite invr_eq0 gt_eqF.
have admissible : first_variation_admissible G (fun x => M^-1 *: g x)
    (fun x => M^-1 *: Dg x).
  split; first exact: test_field_scale.
  - apply: subset_trans spt_g; apply: closureS=> x scaled gx; apply: scaled.
    by rewrite /= gx scaler0.
  - move=> x; rewrite inner_normZ ger0_norm; last by rewrite invr_ge0 ltW.
    by rewrite mulrC ler_pdivrMr // mul1r; exact: bound_M.
have := allard_first_variation_test_locality is_Z is_Z' open_G same admissible.
rewrite (first_variation_scale _ is_Z test_g) (first_variation_scale _ is_Z' test_g).
by move/(mulfI nonzero).
Qed.

(** Source for [slice_local_variation_measurable]: Federer 2.1.2, p. 54,
    and Allard 4.2, p. 435: open sets are measurable with respect to the
    total first variation ‖δV‖ of a varifold V in W, the supremum of the
    measures ‖δ(V_C)‖ ⌞ interior C over the compact sets C ⊆ W. Supporting
    lemma. *)
Lemma slice_local_variation_measurable (V : set GW -> \bar R) (G : set X) :
  @allard_local_varifold R n k W V -> open G -> measure_measurable (variation V) G.
Proof.
move=> is_V open_G.
have measure_nu := allard_local_total_first_variation_is_measure is_V.
apply/(measure_measurable_finite_test measure_nu)=> T finite_T.
pose core (C : set X) := compact C /\ C `<=` W.
pose comp C := measure_restrict (total_first_variation (cut V C)) (interior C).
have spec A : is_extended_real_supremum [set z | exists C, core C /\ z = comp C A]
    (variation V A).
  exact: measure_family_supremum_specification.
have component C A : core C -> comp C A = variation V (interior C `&` A).
  move=> [compact_C C_W].
  by rewrite (allard_local_total_first_variationE is_V compact_C C_W) // => x [].
have finite A : A `<=` T -> variation V A = (fine (variation V A))%:E.
  move=> sub; rewrite fineK // ge0_fin_numE ?measure_nonnegative //.
  exact: le_lt_trans (measure_mono measure_nu sub) finite_T.
pose v A := fine (variation V A).
have key C D : core C -> core D ->
    v (interior C `&` (T `&` G)) + v (interior D `&` (T `\` G)) <= v T.
  move=> [compact_C C_W] [compact_D D_W].
  pose F := C `|` D.
  have compact_F : compact F := compactU compact_C compact_D.
  have F_W : F `<=` W by move=> x [Cx|Dx]; [exact: C_W | exact: D_W].
  have CF : interior C `<=` interior F by apply: interiorS=> x Cx; left.
  have DF : interior D `<=` interior F by apply: interiorS=> x Dx; right.
  have is_cut := allard_local_base_cut_varifold is_V compact_F F_W.
  pose mu := total_first_variation (cut V F).
  have measure_mu : is_measure mu := total_first_variation_is_measure is_cut.
  have measurable_G : measure_measurable mu G.
    apply: (borel_regular_borel_measurable measure_mu
      (total_first_variation_borel_regular is_cut)).
    exact: open_borel_set.
  have value A : A `<=` interior F -> variation V A = mu A.
    by move=> sub; rewrite (allard_local_total_first_variationE is_V compact_F F_W sub).
  have split_F := measurable_G (interior F `&` T).
  have first : (variation V (interior C `&` (T `&` G)) <=
      mu ((interior F `&` T) `&` G))%E.
    rewrite -value; last by move=> x [[]].
    by apply: (measure_mono measure_nu)=> x [Cx [Tx Gx]]; split=> //; split=> //;
      exact: CF.
  have second : (variation V (interior D `&` (T `\` G)) <=
      mu ((interior F `&` T) `\` G))%E.
    rewrite -value; last by move=> x [[]].
    by apply: (measure_mono measure_nu)=> x [Dx [Tx Gx]]; split=> //; split=> //;
      exact: DF.
  have whole : (mu (interior F `&` T) <= variation V T)%E.
    rewrite -value; last by move=> x [].
    by apply: (measure_mono measure_nu)=> x [].
  have total := leeD first second.
  rewrite -split_F in total.
  have := le_trans total whole.
  rewrite (finite (interior C `&` (T `&` G))); last by move=> x [_ []].
  rewrite (finite (interior D `&` (T `\` G))); last by move=> x [_ []].
  by rewrite (finite T) // -EFinD lee_fin.
have step1 D : core D -> v (T `&` G) <= v T - v (interior D `&` (T `\` G)).
  move=> core_D; rewrite -lee_fin -(finite _ (@subIsetl _ _ _)).
  apply: (extended_real_supremum_least (spec (T `&` G)))=> _ [C [core_C ->]].
  rewrite component // (finite _); last by move=> x [_ []].
  by rewrite lee_fin; have := key C D core_C core_D; rewrite /v; lra.
have step2 : v (T `\` G) <= v T - v (T `&` G).
  rewrite -lee_fin -(finite _ (fun x (hx : (T `\` G) x) => hx.1)).
  apply: (extended_real_supremum_least (spec (T `\` G)))=> _ [D [core_D ->]].
  rewrite component // (finite _); last by move=> x [_ []].
  by rewrite lee_fin; have := step1 D core_D; rewrite /v; lra.
rewrite (finite (T `&` G) (@subIsetl _ _ _)).
rewrite (finite (T `\` G) (fun x (hx : (T `\` G) x) => hx.1)) (finite T) //.
by rewrite -EFinD lee_fin; move: step2; rewrite /v; lra.
Qed.

(** Source for [allard_4_10_1_open]: Allard 4.10(1), pp. 441–442;
    blueprint al:4.10(1). Suppose W is an open subset of R^n, V ∈ V_k(W),
    ‖δV‖ is a Radon measure on W, η has the property 4.3(2), r ∈ R,
    f : W → R is continuous, g ∈ X(W), C ⊆ W is compact with
    spt g ⊆ interior C, and f is smooth on an open set O ⊆ W containing
    spt ‖V‖ ∩ {x : f(x) = r} ∩ spt g, with differential Df and gradient
    grad f. Let χ be the characteristic function of {x : r < f(x)}. Then
    V ⌞ {(x, S) : r < f(x)} ∈ V_k(W), the limit below exists, and
      δV(χ g) = δ(V ⌞ {(x, S) : r < f(x)})(g)
        + lim_{h → 0+} h^{-1} ∫_{{(x, S) : r < f(x) < r + h}}
            S(g(x)) • grad f(x) dV(x, S),
    where δV(χ g) = ∫ χ(x) g(x) • η(x) d‖δV‖ x. Direct formalisation, in
    the representation of the module header. *)
Theorem allard_4_10_1_open (V : set GW -> \bar R) (eta : E -> E) (f : X -> R^o) (r : R)
    (g : E -> E) (Dg : E -> Hom E E) (C O : set X) (Df : E -> Hom E R^o) (gradf : E -> E) :
  open W -> @allard_local_varifold R n k W V ->
  (forall D : set X, compact D -> D `<=` W -> (variation V D < +oo)%E) ->
  (forall (D : set X) (g' : E -> E) (Dg' : E -> Hom E E), compact D -> D `<=` W ->
    is_first_variation_test_field setT g' Dg' -> spt g' `<=` interior D ->
    is_measure_integral (variation V) (rt (fun x : X => dot (g' x) (eta x)))
      (first_variation (cut V D) Dg')%:E) ->
  (forall x, W x -> {for x, continuous (f : X -> S)}) ->
  is_first_variation_test_field setT g Dg ->
  compact C -> C `<=` W -> spt g `<=` interior C -> open O -> O `<=` W ->
  W `&` measure_support (varifold_weight (ambient V)) `&` [set x | f x = r] `&` spt g `<=` O ->
  norm_class_all_orders hN hAbs O f ->
  (forall x, O x -> has_norm_differential N abs O f x (Df x)) ->
  (forall x, O x -> is_differential_gradient dot (Df x) (gradf x)) ->
  @allard_local_varifold R n k W (allard_superlevel_varifold V f r) /\
  exists (a l d : R) (I : R -> R),
    [/\ is_measure_integral (variation V)
          (rt (fun x : X => (if r < f x then 1 else 0) * dot (g x) (eta x))) a%:E,
      0 < d,
      forall h, 0 < h < d ->
        is_measure_subset_integral (ambient V) [set z : GB | r < f z.1 < r + h]
          (rt (fun z : GB => dot ((set_val z.2 : Hom E E) (g z.1)) (gradf z.1))) (I h)%:E,
      h^-1 * I h @[h --> 0^'+] --> l &
      a = first_variation (cut (allard_superlevel_varifold V f r) C) Dg + l].
Proof.
move=> open_W is_V finite_V rep continuous_f test_g compact_C C_W spt_C open_O O_W level_O
  class_f diff_f grad_f.
have [measure_V radon_V] := is_V.
pose Ar := [set z : GW | r < f (set_val z).1].
have open_Ar : open Ar.
  apply: open_comp (open_gt (y := r))=> z _.
  have Wz : W (set_val z).1 := set_valP z.
  have cf : {for (set_val z).1, continuous (f : X -> R^o)} := continuous_f _ Wz.
  have inner := continuous_comp (@metric_subset_inclusion_continuous R GB (pi @^-1` W) z)
    (@grassmann_bundle_point_continuous R n k _).
  exact: (continuous_comp inner cf).
have local_Vr : @allard_local_varifold R n k W (allard_superlevel_varifold V f r).
  exact: allard_local_varifold_restrict is_V (open_borel_set open_Ar).
split=> //.
have [W' [H [varifold_W' radon_W' [open_H [C_H H_W]] same_W [same_weight same_delta]]]] :=
  @allard_radial_local_varifold R n k W V C is_V open_W compact_C C_W finite_V.
have [chi [Dchi [Nb [K [M [[open_Nb [C_Nb one_Nb]] [compact_K [K_W off_K]]
    [continuous_chi _] _ _]]]]]] :=
  @allard_radial_smooth_localisation R n W C open_W compact_C C_W.
pose ft x : R^o := chi x * f x.
have ft_f x : Nb x -> ft x = f x by move=> Nbx; rewrite /ft one_Nb // mul1r.
have continuous_ft : continuous (ft : X -> S).
  move=> x; case: (pselect (W x))=> [Wx|notWx].
    have cf : {for x, continuous (f : X -> R^o)} := continuous_f x Wx.
    have cchi : {for x, continuous (chi : X -> R^o)} := continuous_chi x.
    exact: cvgM cchi cf.
  have notKx : ~ K x by move=> Kx; exact: notWx (K_W x Kx).
  have closed_K : closed K := compact_closed (@metric_hausdorff R X) compact_K.
  have nbhs_x : nbhs x (~` K) := open_nbhs_nbhs (conj (closed_openC closed_K) notKx).
  have ftx : ft x = 0 by rewrite /ft (off_K x notKx).1 mul0r.
  move=> P /nbhs_singleton P0; apply: (filterS _ nbhs_x)=> y notKy /=.
  by rewrite /ft (off_K y notKy).1 mul0r -ftx.
pose O' := O `&` Nb.
have open_O' : open O' := openI open_O open_Nb.
have class_ft : norm_class_all_orders hN hAbs O' ft.
  move=> j; apply: (norm_class_domain_agreement (f := f)).
    by move=> x [_ Nbx]; rewrite ft_f.
  apply: (norm_class_open_restriction (A := O)); first by move=> x [].
    by move=> x O'x; exact: open_norm_domain_interior open_O' O'x.
  exact: class_f j.
have diff_ft x : O' x -> has_norm_differential N abs O' ft x (Df x).
  move=> O'x; apply: (norm_differential_domain_agreement (f := f) hN).
    by move=> y [_ Nby]; rewrite ft_f.
  apply: (norm_differential_restrict (A := O)); first by move=> y [].
    exact: open_norm_domain_interior open_O' O'x.
  exact: diff_f x O'x.1.
have grad_ft x : O' x -> is_differential_gradient dot (Df x) (gradf x).
  by move=> O'x; exact: grad_f x O'x.1.
have measure_ambient : is_measure (ambient V).
  exact: (measure_pushforward_is_measure (set_val : GW -> GB) measure_V).
have spt_W' x : H x -> measure_support (varifold_weight W') x ->
    measure_support (varifold_weight (ambient V)) x.
  move=> Hx spt_x.
  exact: (support_open_agreement (allard_3_1 varifold_W').1
    (measure_pushforward_is_measure pi measure_ambient) open_H Hx same_weight spt_x).
have spt_g_C x : spt g x -> C x := fun gx => @interior_subset X C x (spt_C x gx).
have level_O' : measure_support (varifold_weight W') `&` [set x | ft x = r] `&` spt g `<=` O'.
  move=> x [[spt_x level] gx].
  have Cx := spt_g_C x gx.
  have Nbx := C_Nb x Cx.
  split=> //; apply: level_O; split=> //; split; last by rewrite /= -ft_f.
  by split; [exact: C_W | exact: spt_W' (C_H x Cx) spt_x].
have g_off x : ~ H x -> g x = 0.
  move=> notHx; apply: contrapT=> gx; apply: notHx; apply: C_H; apply: spt_g_C.
  exact: subset_closure.
have measure_var := allard_local_total_first_variation_is_measure is_V.
have measure_delta := total_first_variation_is_measure varifold_W'.
have transfer (F : X -> R) b : (forall x, ~ H x -> F x = 0) ->
    is_measure_integral (total_first_variation W') (rt F) b <->
    is_measure_integral (variation V) (rt F) b.
  move=> vanish.
  apply: (allard_local_integral_agreement measure_delta measure_var
    (radon_open_measurable radon_W' open_H)
    (slice_local_variation_measurable is_V open_H) _ vanish).
  by move=> B sub; rewrite same_delta.
have is_cutV := allard_local_base_cut_varifold is_V compact_C C_W.
have same_cut A : A `<=` pi @^-1` interior C -> cut V C A = W' A.
  move=> sub; rewrite allard_local_base_cut_agreement.
    by rewrite same_W // => z Az; apply: C_H; apply: (@interior_subset X C); exact: sub.
  by move=> z Az; apply: (@interior_subset X C); exact: sub.
have rep' g' Dg' : is_first_variation_test_field setT g' Dg' -> spt g' `<=` spt g ->
    is_measure_integral (total_first_variation W') (rt (fun x => dot (g' x) (eta x)))
      (first_variation W' Dg')%:E.
  move=> test_g' spt_g'.
  have spt_int : spt g' `<=` interior C := subset_trans spt_g' spt_C.
  rewrite -(slice_first_variation_locality is_cutV varifold_W' (@open_interior X C) same_cut
    test_g' spt_int).
  apply/transfer; last exact: rep.
  move=> x notHx; have -> : g' x = 0.
    apply: contrapT=> gx; apply: notHx; apply: C_H; apply: (@interior_subset X C).
    by apply: spt_int; exact: subset_closure.
  exact: (bil0l (inner_bilinear P)).
have [varifold_A' [a [l [d [I [integral_a positive_d integral_I limit_I identity]]]]]] :=
  slice_superlevel_identity varifold_W' radon_W' rep' continuous_ft test_g open_O' level_O'
    class_ft diff_ft grad_ft.
exists a, l, d, I; split=> //.
- have -> : (fun x : X => (if r < f x then 1 else 0) * dot (g x) (eta x)) =
      (fun x : X => (if r < ft x then 1 else 0) * dot (g x) (eta x)).
    apply: funext=> x; case: (pselect (g x = 0))=> [g0|gx].
      by rewrite g0 (bil0l (inner_bilinear P)) !mulr0.
    by rewrite ft_f //; apply: C_Nb; apply: spt_g_C; exact: subset_closure.
  apply/transfer=> // x notHx.
  by rewrite (g_off x notHx) (bil0l (inner_bilinear P)) mulr0.
- move=> h range.
  pose T (z : GB) := dot ((set_val z.2 : Hom E E) (g z.1)) (gradf z.1).
  pose Tf (z : GB) := if r < f z.1 < r + h then T z else 0.
  pose Tft (z : GB) := if r < ft z.1 < r + h then T z else 0.
  have T0 z : g z.1 = 0 -> T z = 0.
    by move=> g0; rewrite /T g0 !linear0 (bil0l (inner_bilinear P)).
  have same_T : Tft = Tf.
    apply: funext=> z; rewrite /Tft /Tf; case: (pselect (g z.1 = 0))=> [g0|gz].
      by rewrite T0 //; case: ifP; case: ifP.
    by rewrite ft_f //; apply: C_Nb; apply: spt_g_C; exact: subset_closure.
  have on_t z : [set z : GB | r < ft z.1 < r + h] z -> Tft z = T z.
    by move=> inside; rewrite /Tft inside.
  have off_t z : ~ [set z : GB | r < ft z.1 < r + h] z -> Tft z = 0.
    by move=> outside; rewrite /Tft ifN //; apply/negP.
  have on_f z : [set z : GB | r < f z.1 < r + h] z -> Tf z = T z.
    by move=> inside; rewrite /Tf inside.
  have off_f z : ~ [set z : GB | r < f z.1 < r + h] z -> Tf z = 0.
    by move=> outside; rewrite /Tf ifN //; apply/negP.
  have total := (real_subset_integral_total W' _ on_t off_t).1 (integral_I h range).
  rewrite same_T in total.
  apply/(real_subset_integral_total (ambient V) _ on_f off_f).
  have open_piH : open (pi @^-1` H).
    by move/continuousP: (@grassmann_bundle_point_continuous R n k); apply.
  have measurable_ambient : measure_measurable (ambient V) (pi @^-1` H).
    apply: pushforward_measurable_from_preimage; apply: (radon_open_measurable radon_V).
    by move/continuousP: (@metric_subset_inclusion_continuous R GB (pi @^-1` W)); apply.
  apply: (allard_local_integral_agreement (varifold_measure varifold_W') measure_ambient
    (radon_open_measurable (varifold_radon varifold_W') open_piH) measurable_ambient
    same_W _ _).1 total.
  by move=> z notHz; rewrite /Tf T0 ?if_same //; exact: g_off.
- rewrite identity; congr (_ + _); symmetry.
  apply: (slice_first_variation_locality
    (allard_local_base_cut_varifold local_Vr compact_C C_W) varifold_A' (@open_interior X C) _
    test_g spt_C)=> A sub.
  have sub_C : A `<=` pi @^-1` C.
    by move=> z Az; apply: (@interior_subset X C); exact: sub.
  rewrite allard_local_base_cut_agreement // /measure_restrict same_W; last first.
    by move=> z [_ Az]; apply: C_H; exact: sub_C.
  rewrite /allard_local_to_ambient /measure_pushforward /allard_superlevel_varifold
    /measure_restrict; congr V.
  apply/seteqP; split=> z [left right].
  - have Nbz : Nb (set_val z).1 by apply: C_Nb; exact: sub_C _ right.
    by split=> //=; rewrite ft_f.
  - have Nbz : Nb (set_val z).1 by apply: C_Nb; exact: sub_C _ right.
    by split=> //=; rewrite -ft_f.
Qed.

End SuperlevelVariationOpen.
