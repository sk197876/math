(** Federer (1969), 4.3.16, pp. 456–457. A global first-class
    chart with uniform upper and lower distance bounds takes
    the rescaled coordinate plane to its actual differential
    plane in the local flat topology. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness LipschitzUP LipschitzBasic
  NormRegularity NormDifferentialLipschitzBound AffineMaps EuclideanAffineSmooth
  EuclideanFundamentalCurrent EuclideanDistributionMeasureContext
  TopDifferentialJetFamily
  CurrentSpaces CurrentBoundary CurrentBoundarySupport CurrentSupportLinearUnion
  CurrentProperSupport CurrentMassSealed CurrentMassBasic FlatCurrentsUP
  FlatCurrentFinite FlatCurrentScalarClosure IntegralCurrentLocalClasses
  IntegralCurrentUnionInclusions CurrentLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardSealed CurrentLipschitzAffineChainSealed
  CurrentTangentLocalFlat CurrentTangentChartScaling CurrentTangentChartBoundary
  CurrentTangentChartRegularity CurrentTangentCompactHomotopy
  CurrentTangentFundamentalCut CurrentTangentImageGerm
  InnerMetric.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentChartFlatLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables j n : nat.
Local Notation m := j.+1.
Local Notation X i := (R_n R i).
Local Notation NX i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hNX i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation XT i := (real_norm_metric_space (hNX i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun (x : X i) (_ : True) =>
  @norm_full_domain_interior R (X i) (NX i) x).
Local Notation C i k := (@current_space R h2 i (Full i) (hFull i) k).
Local Notation M i k := (@CurrentMass.value R h2 i k (Full i) (hFull i)).
Local Notation spt i k := (@current_support R h2 i (Full i) (hFull i) k).
Local Notation hI := (fun (_ : X m) (_ : True) => (Logic.I : True)).
Local Notation E := (@euclidean_fundamental_current R h2 m).
Variables (f : X m -> X n) (b : X m) (D : Hom (X m) (X n)).
Variables (a c : R).
Hypotheses (ha : 0 < a) (hc : 0 < c).
Hypothesis hFClass : norm_class (hNX m) (hNX n) (Full m) f 1%N.
Hypothesis hD : has_norm_differential (NX m) (NX n) (Full m) f b D.
Hypothesis hFC : forall x y,
  a * NX m (x - y) <= NX n (f x - f y) <= c * NX m (x - y).
Hypothesis hDL : forall x, a * NX m x <= NX n (D x).
Local Notation chart r := (@current_tangent_chart_rescale R m n f b r).
Local Notation Local g :=
  (@is_locally_metric_lipschitz R (XT m) (XT n) (Full m) g).
Local Notation Proper g T := (@is_current_proper_on_support R h2 m n m
  (Full m) (hFull m) (Full n) T g hI).
Hypothesis hProperF : forall r : R, 0 < r -> forall T, Proper (chart r) T.
Hypothesis hProperD : forall T, Proper D T.
Arguments hProperF : clear implicits.
Arguments hProperD : clear implicits.

(** Source for [current_tangent_chart_local]: the global Lipschitz
    bounds give locally Lipschitz actual charts, as used in the
    4.1.14 homotopy on p. 457. *)
Local Lemma current_tangent_chart_local (g : X m -> X n) :
  (forall x y, NX n (g x - g y) <= c * NX m (x - y)) -> Local g.
Proof.
move=> hC.
have hl : @is_metric_lipschitz_bound R (XT m) (XT n) (Full m) g c.
  split; first exact: ltW hc.
  by move=> x y _ _; rewrite !real_norm_metric_distanceE; exact: hC.
exact: metric_lipschitz_is_local (metric_lipschitz_of_bound hl).
Qed.

(** Source for [current_tangent_chart_rescaled_upper]: the actual
    upper bound of the rescaled chart in 4.3.16, p. 457. *)
Local Lemma current_tangent_chart_rescaled_upper r (hr : 0 < r) x y :
  NX n (chart r x - chart r y) <= c * NX m (x - y).
Proof. exact: (andP (@current_tangent_chart_rescale_bounds R m n
  f b a c r hr hFC x y)).2. Qed.

(** Source for [current_tangent_chart_rescaled_lower]: the actual
    lower bound of the rescaled chart in 4.3.16, p. 457. *)
Local Lemma current_tangent_chart_rescaled_lower r (hr : 0 < r) x :
  a * NX m x <= NX n (chart r x).
Proof.
have e : chart r 0 = 0.
  by rewrite /current_tangent_chart_rescale scaler0 addr0 subrr scaler0.
have h := (andP (@current_tangent_chart_rescale_bounds R m n
  f b a c r hr hFC x 0)).1.
by rewrite subr0 e subr0 in h.
Qed.

(** Source for [current_tangent_chart_differential_upper]: the same
    upper bound controls the actual limiting linear map, by 3.2.3,
    p. 244, used for the filling on p. 457. *)
Local Lemma current_tangent_chart_differential_upper x y :
  NX n (D x - D y) <= c * NX m (x - y).
Proof.
rewrite -(linearB (hom_as_linear D)).
apply: (@norm_differential_global_lipschitz_bound R (X m) (X n)
  (NX m) (NX n) (hNX m) (hNX n) f b D c hD).
by move=> v w; exact: (andP (hFC v w)).2.
Qed.

Local Notation hf r hr := (current_tangent_chart_local
  (@current_tangent_chart_rescaled_upper r hr)).
Local Notation hd := (current_tangent_chart_local
  current_tangent_chart_differential_upper).
Local Notation Loc T := (@is_locally_flat_current R h2 m m (Full m)
  (hFull m) T).
Local Notation Flat := (@is_flat_current R h2 m m (Full m) (hFull m)).
Local Notation P g hg T hT hp :=
  (@CurrentLipschitzPushforward.value R h2 m n m (Full m) (Full n)
    (hFull m) (hFull n) g hI hg T hT hp).
Local Notation P0 g hg T hT :=
  (@CurrentFlatLipschitzPushforward.value R h2 m n m (Full m) (Full n)
    (hFull m) (hFull n) g hI hg T hT).

(** Source for [current_tangent_chart_flat_limit]: the explicit
    compact filling used for the class-one case of 4.3.17(1),
    p. 457, applied to the whole fundamental source plane. *)
Theorem current_tangent_chart_flat_limit (hE : Loc E) :
  @is_current_local_flat_limit_at_infinity R h2 n m
    (fun r hr => P (chart r) (hf r hr) E hE (hProperF r hr E))
    (P D hd E hE (hProperD E)).
Proof.
move=> W hW hCW delta hDelta.
pose IT := inner_metric_space (@euclidean_inner_productP R n).
have hCI : @compact IT (closure W).
  have hC := continuous_compact
    (continuous_subspaceT (@euclidean_distribution_norm_to_inner R n)) hCW.
  by rewrite image_id in hC.
have [s hs] := @compact_norm_bounded R n (closure W) hCI.
pose t := Num.max 1 s + 1.
have ht : 0 < t.
  have hT : (1 : R) <= Num.max 1 s by rewrite le_max lexx.
  rewrite /t; lra.
pose k := (t + 1) / a.
have hSa : a * k = t + 1 by rewrite /k mulrC divfK ?gt_eqF.
have hNW y : W y -> NX n y < t.
  move=> hy.
  have h := hs y (@subset_closure (XT n) W y hy).
  have hT : s <= Num.max 1 s by rewrite le_max lexx orbT.
  rewrite /t; lra.
pose Q := @current_tangent_fundamental_ball_cut R h2 m k.
have hQ := @current_tangent_fundamental_ball_rectifiable R h2 m k.
have [hFlat hFin] := rectifiable_current_is_flat_finite_mass hQ.
have [u [hu eu]] := current_finite_mass_value hFin.
have hQL : Loc Q.
  move=> gamma; exact: flat_current_scalar_multiplier hFlat.
pose e := Num.min (1 / 2) (delta / (1 + c ^+ m * u)).
have hcu : 0 <= c ^+ m * u := mulr_ge0 (exprn_ge0 _ (ltW hc)) hu.
have hDen : 0 < 1 + c ^+ m * u by lra.
have he : 0 < e.
  rewrite /e lt_min; apply/andP; split.
    by apply: divr_gt0 ltr01 _; rewrite ltr0n.
  exact: divr_gt0 hDelta hDen.
have he1 : e <= 1.
  have h : e <= 1 / 2 by rewrite /e ge_min lexx.
  lra.
have hSmall : e * c ^+ m * u < delta.
  have h1 : e <= delta / (1 + c ^+ m * u).
    by rewrite /e ge_min lexx orbT.
  move: h1; rewrite (ler_pdivlMr _ _ hDen) mulrDr mulr1 => h1.
  rewrite -mulrA; lra.
have hK0 : 0 <= k := divr_ge0 (addr_ge0 (ltW ht) ler01) (ltW ha).
have [L [hL hNear]] := @current_tangent_chart_rescale_uniform R m n
  f b D k e hD hK0 he.
exists L; split; first exact hL.
move=> r hr hRL.
have hDClass : norm_class (hNX m) (hNX n) (Full m) D 1%N.
  exact: (@euclidean_affine_map_smooth R m n (Full m) (hFull m) D
    (linear_affine_map (hom_as_linear D)) 1%N).
have hDcap := @current_tangent_chart_differential_cap R m n D c
  hDClass (ltW hc) current_tangent_chart_differential_upper.
have hFClassR := @current_tangent_chart_rescale_class R m n f 1%N
  b r hFClass.
have hFcap := @current_tangent_chart_differential_cap R m n (chart r) c
  hFClassR (ltW hc) (@current_tangent_chart_rescaled_upper r hr).
have hBall x : spt m m Q x -> NX m x <= k.
  move=> hx.
  have h := @current_tangent_fundamental_ball_support R h2 m k x hx.
  change (is_true (mdist (0 : XT m) x <= k)) in h.
  by move: h; rewrite real_norm_metric_distanceE sub0r inner_normN.
have hDisp x : spt m m Q x -> NX n (chart r x - D x) <= e.
  by move=> hx; exact: hNear r hRL x (hBall x hx).
have [hH hMass] := @current_tangent_compact_homotopy_mass R h2 m n
  D (chart r) hd (hf r hr) m Q hFlat c e hQ (ltW hc) hDcap hFcap hDisp.
have hMass' : (M n m.+1
    (@CurrentLipschitzAffineChain.value R h2 m n m (Full m) (Full n)
      (hFull m) (hFull n) D (chart r) hd (hf r hr) Q hFlat
      (fun _ _ _ _ => Logic.I)) < delta%:E)%E.
  apply: le_lt_trans hMass _.
  by rewrite eu -EFinM lte_fin.
have hBdOff z x : 0 <= z <= 1 ->
    spt m j (@current_boundary R h2 m j (Full m) (hFull m) Q) x ->
    ~ W ((1 - z) *: D x + z *: chart r x).
  move=> hz hx.
  have eX := @current_tangent_fundamental_ball_boundary R h2 j k x hx.
  have hDX := hDL x.
  rewrite eX hSa in hDX.
  have hBound : t + e <= NX n (D x) by lra.
  have hSource := @current_boundary_support_subset R h2 m j (Full m)
    (hFull m) Q x hx.
  exact: (@current_tangent_chart_segment_avoids R n W (D x) (chart r x)
    t e z hNW hBound (hDisp x hSource) hz).
have hFill := @current_tangent_positive_compact_homotopy_near R h2 m n
  D (chart r) hd (hf r hr) j Q hFlat W delta hH hMass' hBdOff.
have hPre g : (forall x, a * NX m x <= NX n (g x)) ->
    forall x, spt m m (E - Q) x -> ~ W (g x).
  move=> hG x hx hxW.
  have hOff := @current_tangent_fundamental_ball_germ R h2 m k x hx.
  apply: hOff.
  have hGX := hG x.
  have hW0 := hNW (g x) hxW.
  have hN0 : a * NX m x < a * k by rewrite hSa; lra.
  change (is_true (mdist (0 : XT m) x < k)).
  by rewrite real_norm_metric_distanceE sub0r inner_normN
    -(ltr_pM2l ha).
have hGermF := @current_tangent_image_germ R h2 m n m (chart r)
  (hf r hr) E Q hE hQL hFlat (hProperF r hr E) (hProperF r hr Q) W
  (hPre (chart r) (@current_tangent_chart_rescaled_lower r hr)).
have hGermD := @current_tangent_image_germ R h2 m n m D hd E Q hE hQL
  hFlat (hProperD E) (hProperD Q) W (hPre D hDL).
pose F := P (chart r) (hf r hr) E hE (hProperF r hr E).
pose G := P D hd E hE (hProperD E).
pose A := P0 (chart r) (hf r hr) Q hFlat.
pose B := P0 D hd Q hFlat.
apply: (@current_local_flat_near_replace R h2 n m W delta (F - G) (A - B)
  _ hFill).
have eCurr : F - G - (A - B) = (-1 : R) *: (G - B) + (F - A).
  by rewrite scaleN1r !opprB (addrACA F (- G) B (- A))
    (addrACA B (- G) F (- A)) (addrC F B).
rewrite eCurr.
have hU := @current_support_linear_union R h2 n m (Full n) (hFull n)
  (-1) (G - B) (F - A).
move=> y /hU [hy|hy]; [exact: hGermD y hy|exact: hGermF y hy].
Qed.
End CurrentTangentChartFlatLimit.
