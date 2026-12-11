(** Allard (1972), proof of 6.1, p. 457. The choice of the level t. With
    f(x) = |T^⊥(x − ỹ)|, V_{1,t} = V ⌞ {(x, S) : f(x) < t} and
    V_{2,t} = V ⌞ {(x, S) : f(x) > t}, there exists t with ρ + σ < t < ρ + 2σ
    such that V_{1,t} and V_{2,t} have Radon first variation and
      ||δV_{j,t}|| B(y, η) ≤ (ν + 1) σ^{-1} 2ξ ||V|| B(y, η)
    for j = 1, 2 and y ∈ Y_j, display (15) of the proof.
    The level is chosen by the averaged-function argument of the blueprint:
    the function τ ↦ Σ_{(j, y) ∈ Q'} (2ξ ||V|| B(y, η))^{-1} ||δV_{j,τ}|| B(y, η),
    with Q' the pairs with ||V|| B(y, η) > 0, has upper integral over
    {τ : ρ + σ < τ < ρ + 2σ} less than (ν + 1), by 4.10(2) and the hypotheses
    (5) and (6) of 6.1 at the radius η < R. Pairs with ||V|| B(y, η) = 0 are
    handled by an L^1 null set. Detail added to the blueprint: the strict
    inequality uses σ < R, through the bound
    Σ_{Q'} ≤ card Q' (1 + σ/R)/2 < ν + 1. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals constructive_ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom RealMetricBackground MetricClosedBalls MetricSubsetBackground EuclideanClosedBallCompact
  MeasureUP MeasureBasic MeasureSplit MeasureRestriction MeasurePushforward PartialFunctionUP
  PartialFunctionBasic
  ExtendedRealOrderTopology MeasureSubsetIntegral LebesgueScalarMeasure
  NormMetricScaleContinuity.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardOrthogonalComplement AllardSliceVariationStatement
  AllardSliceSelection AllardSplittingFunction AllardSplittingLocal AllardSplittingSlices.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [allard_null_union]: a finite union of null sets is null,
    Federer 2.1.2. Supporting lemma. *)
Lemma allard_null_union (R : realType) (X : choiceType) (mu : set X -> \bar R)
    (I : eqType) (s : seq I) (Z : I -> set X) :
  is_measure mu -> (forall q, q \in s -> mu (Z q) = 0%E) ->
  mu [set x | exists2 q, q \in s & Z q x] = 0%E.
Proof.
move=> hm; elim: s=> [|q s IH] Z0.
  rewrite -(measure_empty hm); congr mu.
  by apply/seteqP; split=> x // [q]; rewrite in_nil.
have Zq : mu (Z q) = 0%E by apply: Z0; exact: mem_head.
have Zs : mu [set x | exists2 i, i \in s & Z i x] = 0%E.
  by apply: IH=> i i_s; apply: Z0; rewrite inE i_s orbT.
apply/eqP; rewrite eq_le (measure_nonnegative hm) andbT.
have := @measure_binary_cover R X mu hm [set x | exists2 i, i \in q :: s & Z i x] (Z q)
  [set x | exists2 i, i \in s & Z i x].
rewrite Zq Zs adde0; apply=> x [i]; rewrite inE=> /orP [/eqP -> hx|i_s hx].
- by left.
- by right; exists i.
Qed.

(** Source for [allard_sum_const]: Σ_{q ∈ s} c = (size s) c. Supporting
    lemma. *)
Lemma allard_sum_const (R : realType) (I : Type) (s : seq I) (c : R) :
  (\sum_(q <- s) (c%:E : \bar R) = ((size s)%:R * c)%:E)%E.
Proof.
elim: s=> [|q s IH]; first by rewrite big_nil mul0r.
by rewrite big_cons IH -EFinD /= -addn1 natrD mulrDl mul1r addrC.
Qed.

Section AllardSplittingLevel.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation S := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n k).
Local Notation G := (projection_grassmann R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation Ball := (@metric_closed_ball R X).
Local Notation lambda := (@lebesgue_scalar_measure R).
Local Notation UI A g := (measure_subset_upper_integral lambda A
  (partial_function_total (g : S -> extended_real_line R))).
Variable W : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` W)).
Local Notation ambient V := (@allard_local_to_ambient R n k W V).
Local Notation weight V := (varifold_weight (ambient V)).
Local Notation variation V := (@allard_local_total_first_variation R n k W V).
Local Notation tilt := (@allard_tilt_integral R n k W).
Local Notation radon V := (forall C : set X, compact C -> C `<=` W -> (variation V C < +oo)%E).
Local Notation sup V f r := (allard_superlevel_varifold V f r).

(** Source for [allard_6_1_level]: the choice of t in the proof of Allard
    6.1, p. 457, by the averaged-function argument of the blueprint:
    ||δV_{j,t}|| B(y, η) ≤ ((ν + 1) / σ) 2ξ ||V|| B(y, η) for (j, y) ∈ Q,
    display (15), with V_{1,t} = V ⌞ {f < t} and V_{2,t} = V ⌞ {f > t}.
    Supporting result. *)
Theorem allard_6_1_level (h4102 : allard_4_10_2_statement R n k) (V : set L -> \bar R)
    (T : G) (yt : E) (Y1 Y2 : {fset X}) (nu : nat) (xi Rad eta sigma rho : R) :
  open W -> @allard_local_varifold R n k W V -> radon V ->
  0 < xi -> 0 < sigma -> sigma < Rad -> 0 <= rho -> 0 < eta -> eta < Rad ->
  (forall y, y \in (Y1 `|` Y2)%fset -> Ball y Rad `<=` W) ->
  (#|` Y1| + #|` Y2| <= nu.+1)%N ->
  (forall y r, y \in (Y1 `|` Y2)%fset -> 0 < r -> r < Rad ->
    (Rad%:E * variation V (Ball y r) <= xi%:E * weight V (Ball y r))%E) ->
  (forall y r, y \in (Y1 `|` Y2)%fset -> 0 < r -> r < Rad ->
    (tilt V T (Ball y r) <= xi%:E * weight V (Ball y r))%E) ->
  let f := allard_splitting_function T yt in
  exists t : R, [/\ rho + sigma < t < rho + 2 * sigma,
    radon (sup V (fun x => (- f x)%R) (- t)%R), radon (sup V f t),
    forall y, y \in Y1 -> (variation (sup V (fun x => (- f x)%R) (- t)%R) (Ball y eta) <=
      ((2 * nu.+1%:R / sigma) * xi)%:E * weight V (Ball y eta))%E &
    forall y, y \in Y2 -> (variation (sup V f t) (Ball y eta) <=
      ((2 * nu.+1%:R / sigma) * xi)%:E * weight V (Ball y eta))%E].
Proof.
move=> open_W is_V radon_V xi0 sigma0 sigma_Rad rho0 eta0 eta_Rad balls card hyp5 hyp6 f.
have [measure_V _] := is_V.
pose a := rho + sigma; pose b := rho + 2 * sigma.
have a0 : 0 < a by rewrite /a; lra.
have ab : a < b by rewrite /a /b; lra.
have ba : b - a = sigma by rewrite /a /b; lra.
have ballW y : y \in (Y1 `|` Y2)%fset -> Ball y eta `<=` W.
  move=> yY x hx; apply: (balls y yY); rewrite /metric_closed_ball /=.
  exact: le_trans hx (ltW eta_Rad).
have compactB y : compact (Ball y eta) := @euclidean_closed_metric_ball_compact R n y eta.
have [almost_f almost_negf _ _] := @allard_splitting_slices R n k W T yt h4102 V a b set0
  open_W is_V radon_V a0 ab compact0 (sub0set _).
have continuous_negf : continuous ((fun x => - f x) : X -> S).
  apply: (@metric_fixed_lipschitz_continuous R X S _ 1 ler01)=> x z.
  rewrite real_line_metric_distanceE inner_metric_distanceE mul1r.
  have [lip1 lip2] := @allard_splitting_lipschitz R n k T yt x z.
  apply: le_trans (le_trans _ lip1) lip2.
  by rewrite -opprD normrN /f.
have local_f r := allard_superlevel_local_varifold r is_V (@allard_splitting_continuous R n k T yt).
have local_negf r := allard_superlevel_local_varifold r is_V continuous_negf.
have variation0 Z B : @allard_local_varifold R n k W Z -> (0 <= variation Z B)%E.
  by move=> is_Z; exact: (measure_nonnegative (allard_local_total_first_variation_is_measure is_Z)).
pose wv y := fine (weight V (Ball y eta)).
have weight_measure : is_measure (weight V).
  by apply: measure_pushforward_is_measure; exact: measure_pushforward_is_measure.
have weight_fin y : y \in (Y1 `|` Y2)%fset -> weight V (Ball y eta) = (wv y)%:E.
  move=> yY; rewrite /wv fineK // ge0_fin_numE; last exact: measure_nonnegative.
  exact: allard_local_weight_finite is_V (compactB y) (ballW y yY).
have wv0 y : 0 <= wv y by rewrite /wv fine_ge0 // measure_nonnegative.
pose g (q : bool * X) (r : S) : \bar R :=
  if q.1 then variation (sup V (fun x => (- f x)%R) (- r)%R) (Ball q.2 eta)
  else variation (sup V f r) (Ball q.2 eta).
have g0 q r : (0 <= g q r)%E by rewrite /g; case: q.1; apply: variation0.
have bound q : q.2 \in (Y1 `|` Y2)%fset ->
    (UI `]a, b[ (g q) <= ((1 + sigma / Rad) * xi * wv q.2)%:E)%E.
  move=> qY.
  have [_ _ bound_f bound_negf] := @allard_splitting_slices R n k W T yt h4102 V a b
    (Ball q.2 eta) open_W is_V radon_V a0 ab (compactB q.2) (ballW q.2 qY).
  have var_fin : variation V (Ball q.2 eta) = (fine (variation V (Ball q.2 eta)))%:E.
    rewrite fineK // ge0_fin_numE; last exact: variation0.
    exact: radon_V (compactB q.2) (ballW q.2 qY).
  have tilt_le := hyp6 q.2 eta qY eta0 eta_Rad.
  have var_le := hyp5 q.2 eta qY eta0 eta_Rad.
  rewrite weight_fin // -EFinM in tilt_le.
  rewrite weight_fin // var_fin -!EFinM lee_fin in var_le.
  set vv := fine (variation V (Ball q.2 eta)) in var_le *.
  have vv_le : sigma * vv <= sigma / Rad * xi * wv q.2.
    have Rad0 : 0 < Rad := lt_trans sigma0 sigma_Rad.
    rewrite -!mulrA; apply: ler_wpM2l; first exact: ltW.
    by rewrite -(ler_pM2l Rad0) !mulrA mulfV ?gt_eqF // mul1r.
  have common : (tilt V T (Ball q.2 eta) + ((b - a) * vv)%:E <=
      ((1 + sigma / Rad) * xi * wv q.2)%:E)%E.
    have vv_le' : ((sigma * vv)%:E <= (sigma / Rad * xi * wv q.2)%:E)%E.
      by rewrite lee_fin.
    rewrite ba; apply: le_trans (leeD tilt_le vv_le') _.
    by rewrite -EFinD lee_fin le_eqVlt; apply/orP; left; apply/eqP; ring.
  rewrite /g; case: (q.1).
  - exact: le_trans bound_negf common.
  - exact: le_trans bound_f common.
pose Q := [seq (true, y) | y <- Y1] ++ [seq (false, y) | y <- Y2].
have memQ q : q \in Q -> q.2 \in (Y1 `|` Y2)%fset /\ (if q.1 then q.2 \in Y1 else q.2 \in Y2).
  rewrite mem_cat=> /orP [/mapP [y yY ->]|/mapP [y yY ->]] /=;
    by split=> //; rewrite in_fsetU yY ?orbT.
have sizeQ : (size Q <= nu.+1)%N by rewrite size_cat !size_map.
pose Q' := [seq q <- Q | 0 < wv q.2].
pose D (q : bool * X) := 2 * xi * wv q.2.
pose K := nu.+1%:R / sigma.
pose Nf := `]a, b[ `\` [set r | radon (sup V f r)].
pose Nr := (fun r : S => - r) @^-1`
  (`](- b), (- a)[ `\` [set r | radon (sup V (fun x => (- f x)%R) r)]).
pose Z q := `]a, b[ `&` [set r | g q r != 0%E].
pose Nz := [set r | exists2 q, q \in [seq q <- Q | ~~ (0 < wv q.2)] & Z q r].
have null_r : lambda Nr = 0%E by rewrite allard_lebesgue_reflection_measure.
have null_z : lambda Nz = 0%E.
  apply: allard_null_union (lebesgue_scalar_is_measure R) _=> q.
  rewrite mem_filter=> /andP [w0 qQ]; have [qY _] := memQ q qQ.
  apply: allard_lebesgue_zero_almost; first by move=> r _; exact: g0.
  apply: le_trans (bound q qY) _.
  have -> : wv q.2 = 0 by apply/eqP; rewrite eq_le wv0 andbT leNgt.
  by rewrite mulr0.
pose N := Nf `|` Nr `|` Nz.
have null_N : lambda N = 0%E.
  have hL := lebesgue_scalar_is_measure R.
  apply/eqP; rewrite eq_le (measure_nonnegative hL) andbT.
  have := @measure_binary_cover R S lambda hL N (Nf `|` Nr) Nz (fun x hx => hx).
  have := @measure_binary_cover R S lambda hL (Nf `|` Nr) Nf Nr (fun x hx => hx).
  rewrite almost_f null_r adde0=> /le_trans h1; rewrite null_z adde0=> /le_trans; apply.
  exact: h1.
have sum_lt : (\sum_(q <- Q') (D q)^-1%:E * UI `]a, b[ (g q) < (K * (b - a))%:E)%E.
  have term q : q \in Q' -> ((D q)^-1%:E * UI `]a, b[ (g q) <= ((1 + sigma / Rad) / 2)%:E)%E.
    rewrite mem_filter=> /andP [wpos qQ]; have [qY _] := memQ q qQ.
    have D0 : 0 < D q by rewrite /D !mulr_gt0.
    apply: le_trans (lee_wpmul2l _ (bound q qY)) _; first by rewrite lee_fin invr_ge0 ltW.
    rewrite -EFinM lee_fin /D le_eqVlt; apply/orP; left; apply/eqP; field.
    by rewrite !gt_eqF // (lt_trans sigma0 sigma_Rad).
  apply: le_lt_trans (_ : (_ <= \sum_(q <- Q') ((1 + sigma / Rad) / 2)%:E)%E) _.
    by rewrite big_seq [in X in (_ <= X)%E]big_seq; apply: lee_sum=> q; exact: term.
  rewrite allard_sum_const lte_fin ba /K divfK ?gt_eqF //.
  have c1 : (1 + sigma / Rad) / 2 < 1.
    have : sigma / Rad < 1 by rewrite ltr_pdivrMr ?mul1r // (lt_trans sigma0 sigma_Rad).
    lra.
  have sizeQ' : ((size Q')%:R <= nu.+1%:R :> R).
    by rewrite ler_nat; apply: leq_trans sizeQ; rewrite size_filter; exact: count_size.
  have c0 : 0 <= (1 + sigma / Rad) / 2.
    by apply: divr_ge0=> //; apply: addr_ge0=> //; apply: divr_ge0; apply: ltW=> //;
      exact: lt_trans sigma0 sigma_Rad.
  apply: le_lt_trans (ler_wpM2r c0 sizeQ') _.
  by rewrite -[X in _ < X]mulr1 ltr_pM2l.
have K0 : 0 <= K by rewrite /K divr_ge0 // ltW.
have D0 q : q \in Q' -> 0 < D q.
  by rewrite mem_filter=> /andP [wpos _]; rewrite /D !mulr_gt0.
have fin q : q \in Q' -> (UI `]a, b[ (g q) < +oo)%E.
  rewrite mem_filter=> /andP [_ qQ]; have [qY _] := memQ q qQ.
  exact: le_lt_trans (bound q qY) (ltry _).
have [t [tab tN tbound]] := allard_averaged_selection (ltW ab) null_N K0
  (fun q r _ _ => g0 q r) D0 fin sum_lt.
have conclude q : q \in Q ->
    (g q t <= ((2 * nu.+1%:R / sigma) * xi)%:E * weight V (Ball q.2 eta))%E.
  move=> qQ; have [qY _] := memQ q qQ.
  rewrite weight_fin // -EFinM.
  have [wpos|wnpos] := boolP (0 < wv q.2).
    have qQ' : q \in Q' by rewrite mem_filter wpos.
    apply: le_trans (tbound q qQ') _.
    by rewrite lee_fin /K /D le_eqVlt; apply/orP; left; apply/eqP; ring.
  have -> : g q t = 0%E.
    apply/eqP; apply: contrapT=> nz; apply: tN; right; exists q.
      by rewrite mem_filter wnpos.
    by split=> //; apply/negP.
  by rewrite lee_fin !mulr_ge0 // ?invr_ge0 ltW.
have t_in : a < t < b by move: tab; rewrite /= in_itv.
exists t; split.
- exact: t_in.
- apply: contrapT=> bad; apply: tN; left; right; split=> //=.
  by rewrite in_itv /= !ltrN2 andbC.
- by apply: contrapT=> bad; apply: tN; left; left; split.
- by move=> y yY; apply: (conclude (true, y)); rewrite mem_cat map_f.
- by move=> y yY; apply: (conclude (false, y)); rewrite mem_cat map_f ?orbT.
Qed.

End AllardSplittingLevel.
