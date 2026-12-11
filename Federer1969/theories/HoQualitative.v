(** MK2.tex, Theorem 6.29 [thm:ho], ll. 2750–2851, with Federer (1969),
    5.2.15, pp. 554–558: the parts of thm:ho without estimates.

    - [ho_hypotheses_federer]: hypotheses (i)–(vii) of thm:ho give the
      hypotheses (1)–(6) of Federer 5.2.15 on the open ball U(b, rho);
      the strong ellipticity (6) comes from W(c, M) (MK2 def:ho:W,
      l. 2174, with Federer 5.2.3, p. 534).
    - [ho_conclusions_of_5_2_14]: assuming 5.2.14, conclusions (class),
      (Omega-s), (Omega-1), (Omega-rec) of thm:ho (MK2 ll. 2812–2834),
      i.e. Federer's (7)–(10) on U(b, rho); no smallness is needed.
    - [ho_E_finite]: the number E of thm:ho, l. 2805, is finite.
    - [ho_homogeneous_omega_first]: if G does not depend on its first
      two variables, the right side of (Omega-1) vanishes, so
      Omega_(i) = 0 (MK2 thm:ho (homog), l. 2844, and its proof,
      l. 3053). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts InnerProductUP InnerNorm
  InnerNormInequalities InnerMetric HilbertFormCompactness ProductInner
  ScalarInnerProduct
  RealNormUP NormMetric NormRegularity NormDifferentialUP
  NormBoundedLinearTopology CurrentMapDifferential SymmetricForms
  SymmetricOperatorNorm CoveringFamilyUP MetricClosedBalls RealPower
  MeasureIntegralUP MeasureSubsetIntegral SummableRealFunctionUP
  RealSubsetIntegralGraph
  EuclideanLebesgueDimensions HolderConstant HolderConstantCalculus
  EllipticL2 EllipticSystemForms EllipticInwardBalls EllipticTestExtension
  FrozenTestIntegrals Federer5214Lemmas FrozenSystemStatements
  RegularityStatement DifferenceQuotientBasics RegularityQ2Data
  RegularityLiftCalculus RegularityOmegaHolder Federer5215Endpoint
  HoStatement HoLegendre HoScaledNormLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HoQualitative.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation TH := (inner_metric_space hH).
Local Notation hXY := (product_inner_productP hX hY).
Local Notation hP := (product_inner_productP hXY hH).
Local Notation P := ((X * Y) * H)%type.
Local Notation NP := (inner_norm hP).
Local Notation GP := (inner_norm_real_norm hP).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation D := (@current_map_differential R m k).
Local Notation B := (@metric_closed_ball R T).
Local Notation Bo := (@metric_open_ball R T).
Local Notation e := (@coordinate_basis R m).

(** Source for [ho_open_ball_interior]: Federer 3.1.1, p. 209: every
    point of an open ball is an interior point. *)
Lemma ho_open_ball_interior (b : T) (r : R) (y : X) :
  Bo b r y -> norm_domain_interior NX (Bo b r) y.
Proof. exact: elliptic_euclidean_ball_interior. Qed.

(** Source for [ho_open_ball_norm_open]: open balls are open in the norm
    topology of R^m (Federer 2.8.1, p. 141). *)
Lemma ho_open_ball_norm_open (b : T) (r : R) : @open NT (Bo b r).
Proof.
rewrite openE=> y hy.
exact: (norm_domain_interior_neighbourhood GX _ y).1
  (ho_open_ball_interior hy).
Qed.

(** Source for [ho_first_zero]: Federer 3.1.11, p. 219: the value
    <0, DG(z)> vanishes. *)
Lemma ho_first_zero (V : set P) (G : P -> R^o) (z : P) :
  regularity_first V G 0 z = 0.
Proof.
have h := regularity_first_linear V G z 1 0 0.
rewrite scale1r addr0 scale1r /= in h.
have := congr1 (fun t : R => t - regularity_first V G 0 z) h.
by rewrite subrr addrK.
Qed.

(** Source for [ho_form_ext]: Federer 1.10.1, p. 43: a symmetric two
    form is determined by its values on pairs. *)
Lemma ho_form_ext (A1 A2 : S_m H R^o 2) :
  (forall sigma tau : H,
    A1 [tuple sigma; tau] = A2 [tuple sigma; tau]) -> A1 = A2.
Proof.
move=> h; apply: sform_ext=> t.
have -> : t = [tuple tnth t ord0; tnth t ord_max].
  apply: eq_from_tnth=> j; case: j=> [[|[|j]] hj] //.
  - by rewrite (_ : Ordinal hj = ord0) //; exact: val_inj.
  - by rewrite (_ : Ordinal hj = ord_max) //; exact: val_inj.
exact: h.
Qed.

(** Source for [ho_hypotheses_federer]: MK2 thm:ho, hypotheses (i)–(vii),
    ll. 2754–2797, give Federer 5.2.15(1)–(6), p. 554, on U(b, rho): f
    restricted to the open ball, with (6) from W(c, M) (def:ho:W,
    l. 2174; Federer 5.2.3, p. 534). *)
Lemma ho_hypotheses_federer (c M : R) (q : nat) (V : set P)
    (G : P -> R^o) (U : set X) (f : X -> Y) (delta : R)
    (A : X -> S_m H R^o 2) (b : T) (rho : R) (Z : set P)
    (alpha : nat -> R) :
  0 < c -> 0 < delta -> delta < 1 ->
  ho_hypotheses c M q V G U f delta A b rho Z alpha ->
  federer_5_2_15_hypotheses q V G (Bo b rho) f delta A.
Proof.
move=> hc hd0 hd1 [hq [hVo [hG [hUo [hf [hfin [hUV [hEL [hA [hrho
  [hBU [hZV [hZc [hZ [hal hW]]]]]]]]]]]]]]].
set W := Bo b rho.
have hWB : W `<=` B b rho by move=> x hx; exact: ltW.
have hWU : W `<=` U := subset_trans hWB hBU.
have hUint y : U y -> norm_domain_interior NX U y.
  move=> hy; apply: (norm_domain_interior_neighbourhood GX U y).2.
  by move: hUo; rewrite openE=> hUo'; exact: hUo' y hy.
have hWint y : W y -> norm_domain_interior NX W y.
  exact: ho_open_ball_interior.
have hDf x : W x -> D W f x = D U f x.
  by move=> hx; exact: current_map_differential_open_subset hf hWU
    (hWint x hx).
have hlift x : W x -> regularity_lift W f x = regularity_lift U f x.
  by move=> hx; rewrite /regularity_lift hDf.
split=> //; split=> //; split=> //; split; first exact: ho_open_ball_norm_open.
split; first exact: norm_class_one_open_subset hf hWU hWint.
split=> //; split=> //; split.
  rewrite (holder_constant_agree (g := (D U f : T -> TH))); last exact: hDf.
  apply: le_lt_trans hfin.
  by apply: holder_constant_subset=> x; exact: hWU.
split; first by move=> x hx; rewrite hlift //; apply: hUV; exact: hWU.
split.
  move=> th hT.
  have hTU := elliptic_test_enlarge hWU hUint hT.
  have [_ [K [_ [hKW hOff]]]] := hT.
  pose g x := regularity_first V G ((0, th x), D setT th x)
    (regularity_lift U f x).
  have hg0 x : ~ W x -> g x = 0.
    move=> hx; rewrite /g hOff; last by move=> hK; exact: hx (hKW x hK).
    rewrite ((elliptic_test_restricted_gradient hT).2 x hx).
    exact: ho_first_zero.
  have hInt : is_measure_integral mu (real_total_integrand g) 0%:E.
    refine ((@real_subset_integral_total R T mu [set x : T | U x] _ g _ _
      _).1 (hEL th hTU)).
    - move=> x hx; rewrite /g.
      by rewrite -(elliptic_test_open_gradient hT hUint hx).
    - by move=> x hx; apply: hg0=> hWx; exact: hx (hWU x hWx).
  refine ((@real_subset_integral_total R T mu [set x : T | W x] _ g _ _
    _).2 hInt).
  - move=> x hx; rewrite /g -(elliptic_test_open_gradient hT hWint hx).
    by rewrite hlift.
  - by move=> x hx; exact: hg0.
split.
  by move=> x hx sigma tau; rewrite hlift //; apply: hA; exact: hWU.
move=> x hx.
have [Ups [hUps hUpsE]] := hW _ (hZ x (hWB x hx)).
have -> : A x = Ups.
  by apply: ho_form_ext=> sigma tau; rewrite hUpsE hA //; exact: hWU.
by exists c; exact: (ho_legendre_set_bound hc hUps).1.
Qed.

(** Source for [ho_conclusions_of_5_2_14]: MK2 thm:ho (class),
    (Omega-s), (Omega-1), (Omega-rec), ll. 2812–2834, from Federer
    5.2.15, p. 554, on U(b, rho), assuming the assertion of 5.2.14,
    p. 552; the smallness condition (viii) is not used. *)
Theorem ho_conclusions_of_5_2_14 (c M : R) (q : nat) (V : set P)
    (G : P -> R^o) (U : set X) (f : X -> Y) (delta : R)
    (A : X -> S_m H R^o 2) (b : T) (rho : R) (Z : set P)
    (alpha : nat -> R) :
  federer_5_2_14_holds R m k -> 0 < c -> 0 < delta -> delta < 1 ->
  ho_hypotheses c M q V G U f delta A b rho Z alpha ->
  ho_conclusions q V G f delta A b rho.
Proof.
move=> h5214 hc hd0 hd1 hyp.
exact: federer_5_2_15_of_5_2_14 h5214 _ _ _ _ _ _ _
  (ho_hypotheses_federer hc hd0 hd1 hyp).
Qed.

(** Source for [ho_E_finite]: MK2 thm:ho, l. 2805: under (iii) and
    (vi), E = |Df|_(oo,B(b,rho)) + rho^delta h_delta(Df|B(b, rho)) is
    a nonnegative real number; the Hölder bound of (iii) on U gives
    |Df(x)| <= |Df(b)| + h rho^delta on B(b, rho). *)
Lemma ho_E_finite (c M : R) (q : nat) (V : set P) (G : P -> R^o)
    (U : set X) (f : X -> Y) (delta : R) (A : X -> S_m H R^o 2) (b : T)
    (rho : R) (Z : set P) (alpha : nat -> R) :
  0 < delta ->
  ho_hypotheses c M q V G U f delta A b rho Z alpha ->
  exists E : R, ho_E U f b rho delta = E%:E /\ 0 <= E.
Proof.
move=> hd0 [_ [_ [_ [_ [_ [hfin [_ [_ [_ [hrho [hBU _]]]]]]]]]]].
have hb : B b rho b by rewrite /metric_closed_ball /= mdistxx ltW.
have h0 := holder_constant_nonnegative [set x : T | U x]
  (D U f : T -> TH) delta.
move: hfin h0.
case hh: (holder_constant [set x : T | U x] (D U f : T -> TH) delta)
  => [h||] // _; rewrite lee_fin=> hh0.
have hHb : is_holder_bound [set x : T | U x] (D U f : T -> TH) delta h.
  by apply: holder_constant_finite_bound; rewrite hh.
set a := NH (D U f b) + h * real_power rho delta.
have hsup x : B b rho x -> NH (D U f x) <= a.
  move=> hx.
  have hd := hHb.2 b x (hBU b hb) (hBU x hx).
  rewrite inner_metric_distanceE in hd.
  have hneg (v : H) : NH (- v) = NH v.
    by rewrite -scaleN1r inner_normZ normrN1 mul1r.
  have -> : D U f x = - (D U f b - D U f x) + D U f b.
    by rewrite opprB subrK.
  apply: le_trans (inner_norm_triangle hH _ _) _.
  rewrite hneg addrC /a lerD2l; apply: le_trans hd _.
  apply: ler_wpM2l=> //; apply: real_power_monotone=> //.
  exact: mdist_ge0.
have hHB : (holder_constant (B b rho) (D U f : T -> TH) delta <= h%:E)%E.
  rewrite -hh; apply: holder_constant_subset=> x; exact: hBU.
have hle := @ho_scaled_norm_bound R T TH NH (D U f : T -> TH) (B b rho)
  rho delta a h hsup hHB.
have hge := @ho_scaled_norm_ge_value R T TH NH (D U f : T -> TH)
  (B b rho) rho delta b hb.
rewrite /ho_E; move: hle hge.
case: (@ho_scaled_norm R T TH NH (D U f : T -> TH) (B b rho) rho delta)
  => [E||] //= _; rewrite lee_fin=> hE.
exists E; split=> //; apply: le_trans hE; exact: inner_norm_nonnegative.
Qed.

(** Source for [ho_differential_vanish]: Federer 3.1.1, p. 209: if F is
    constant on the points z + t w of V, then DF(z) w = 0. *)
Lemma ho_differential_vanish (V : set P) (F : P -> R^o) (z w : P)
    (L : Hom P R^o) :
  has_norm_differential NP NS V F z L ->
  (forall t : R, V (z + t *: w) -> F (z + t *: w) = F z) -> L w = 0.
Proof.
move=> hL hF.
have [r [hr hV]] := norm_differential_interior hL.
have hw0 : 0 <= NP w := inner_norm_nonnegative hP w.
have hbound eps : 0 < eps -> `|L w| <= eps * NP w.
  move=> heps.
  have [d [hd hrem]] := norm_differential_remainder hL heps.
  set s := Num.min d r.
  have hs : 0 < s by rewrite lt_min hd hr.
  set t := s / (2 * (NP w + 1)).
  have hw1 : 0 < NP w + 1 by rewrite ltr_wpDl.
  have ht : 0 < t by rewrite divr_gt0 // mulr_gt0.
  have hth : NP (t *: w) < s.
    rewrite inner_normZ (gtr0_norm ht).
    apply: (@le_lt_trans _ _ (t * (NP w + 1))).
      by apply: ler_wpM2l; [exact: ltW|rewrite lerDl].
    rewrite /t invfM mulrA -mulrA mulVf ?gt_eqF // mulr1.
    by rewrite gtr_pMr // invf_lt1 // ltr1n.
  have hVz : V (z + t *: w).
    by apply: hV; apply: lt_le_trans hth _; rewrite ge_min lexx orbT.
  have hd' : NP (t *: w) < d.
    by apply: lt_le_trans hth _; rewrite ge_min lexx.
  have := hrem (t *: w) hVz hd'.
  rewrite hF // subrr sub0r normrN linearZ /= normrM (gtr0_norm ht).
  rewrite inner_normZ (gtr0_norm ht) mulrCA ler_pM2l //.
apply/eqP; rewrite -normr_eq0 eq_le normr_ge0 andbT.
have [hw|hw] := eqVneq (NP w) 0.
  move/eqP: hw; rewrite inner_norm_eq0=> /eqP ->.
  by rewrite linear0 normr0.
have hwp : 0 < NP w by rewrite lt_neqAle eq_sym hw hw0.
rewrite leNgt; apply/negP=> hpos.
have heps : 0 < `|L w| / (2 * NP w) by rewrite divr_gt0 // mulr_gt0.
have := hbound _ heps.
rewrite invfM mulrA mulfVK ?gt_eqF // => h.
have h2 : `|L w| * 2^-1 < `|L w| by rewrite gtr_pMr // invf_lt1 // ltr1n.
by have := lt_le_trans h2 h; rewrite ltxx.
Qed.

(** Source for [ho_cylinder_first]: MK2 thm:ho (homog), proof,
    l. 3053: if G does not depend on its first two variables, then
    <w, DG(z)> = 0 whenever w = (a, y, 0). *)
Lemma ho_cylinder_first (V : set P) (G : P -> R^o) (z w : P) :
  norm_class GP GS V G 1 ->
  (forall z1 z2 : P, V z1 -> V z2 -> z1.2 = z2.2 -> G z1 = G z2) ->
  V z -> w.2 = 0 -> regularity_first V G w z = 0.
Proof.
move=> hG hcyl hz hw.
have [L [hL hLw]] := regularity_first_field hG hz.
rewrite -hLw; apply: ho_differential_vanish hL _=> t ht.
apply: hcyl=> //.
have -> : (z + t *: w).2 = z.2 + t *: w.2 by [].
by rewrite hw scaler0 addr0.
Qed.

(** Source for [ho_cylinder_second]: MK2 thm:ho (homog), proof,
    l. 3053: if G does not depend on its first two variables, then
    <w1 o w2, D^2 G(z)> = 0 whenever w1 = (a, y, 0). *)
Lemma ho_cylinder_second (V : set P) (G : P -> R^o) (z w1 w2 : P) :
  norm_class GP GS V G 2 ->
  (forall z1 z2 : P, V z1 -> V z2 -> z1.2 = z2.2 -> G z1 = G z2) ->
  V z -> w1.2 = 0 -> regularity_second V G w1 w2 z = 0.
Proof.
move=> hG hcyl hz hw.
have hG1 : norm_class GP GS V G 1 := norm_class_lower (isT : (1 <= 2)%N) hG.
have [L [hL hLu]] := regularity_first_differential w1 hG hz.
rewrite -hLu; apply: ho_differential_vanish hL _=> t ht.
by rewrite !(ho_cylinder_first hG1 hcyl).
Qed.

(** Source for [ho_homogeneous_omega_first]: MK2 thm:ho (homog),
    l. 2844, and its proof, l. 3053: if G is independent of its first
    two variables, both terms in (Omega-1) vanish, so Omega_(i) = 0. *)
Theorem ho_homogeneous_omega_first (V : set P) (G : P -> R^o)
    (U : set X) (f : X -> Y) :
  norm_class GP GS V G 2 ->
  (forall z1 z2 : P, V z1 -> V z2 -> z1.2 = z2.2 -> G z1 = G z2) ->
  (forall x, U x -> V (regularity_lift U f x)) ->
  forall (i : 'I_m) x (sigma : H), U x ->
    regularity_first V G ((0, sigma (e i)), 0) (regularity_lift U f x) -
    regularity_second V G ((0, 0), sigma)
      ((e i, regularity_partial hY U f [:: i] x), 0)
      (regularity_lift U f x) = 0.
Proof.
move=> hG hcyl hUV i x sigma hx.
have hz := hUV x hx.
have hG1 : norm_class GP GS V G 1 := norm_class_lower (isT : (1 <= 2)%N) hG.
rewrite (ho_cylinder_first hG1 hcyl hz) //.
rewrite (regularity_second_symmetric _ _ hG hz).
by rewrite (ho_cylinder_second _ hG hcyl hz) // subrr.
Qed.
End HoQualitative.
