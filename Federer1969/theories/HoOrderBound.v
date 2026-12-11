(** MK2.tex, lem:ho:tower, proof of (est), ll. 2672–2740, and thm:ho,
    proof, ll. 2962–3050 (eq:ho:psi-bound, eq:ho:AO), with Federer
    (1969), 3.1.11, pp. 220–223, and 5.2.1, p. 532: bounds of the
    partial derivatives of order at most j in the scaled norm of MK2
    mr:H:cited, l. 2290.

    For an open set U, a set K in U, a weight t > 0 and an exponent
    delta, a map u has the order-j bound B if u is of class j on U and
    t^(size s) (|D_s u|_(oo,K) + t^delta h_delta(D_s u|K)) <= B for
    every sequence s with size s <= j. The definition is recursive:
    [ho_size_bound] is the bound for s = [::], and the order-(j+1)
    bound B of u requires the order-j bound B / t of every D_i u.

    - [ho_size_bound_scaled]: the size bound gives the scaled norm
      bound of [ho_scaled_norm];
    - [ho_order_bound_le], [ho_order_bound_lower],
      [ho_order_bound_class], [ho_order_bound_agree];
    - sums [ho_order_bound_add], finite sums [ho_order_bound_sum],
      constant factors [ho_order_bound_scale], bounded linear images
      [ho_order_bound_hom];
    - products [ho_order_bound_product]: real factor times a vector,
      with the bound 2^j B_u B_h (the product rule of 3.1.11 and MK2
      eq:hnorm:mult). *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal ereal topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerProductUP InnerNorm InnerNormInequalities
  InnerMetric HilbertFormCompactness ScalarInnerProduct RealNormUP
  NormDifferentialUP
  NormRegularity NormRegularityOperations NormRegularityBilinear
  NormRegularityLinearMaps RealPower HolderConstant RegularityStatement
  RegularityJetPartials RegularityJetRecursion RegularityLinearCalculus
  RegularityLinearStep HoStatement HoScaledNormLaws HoScaledNormProduct.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HoOrderBound.
Variables (R : realType) (m : nat) (W : lmodType R) (C : W -> W -> R).
Hypothesis hC : is_inner_product C.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NW := (inner_norm hC).
Local Notation GW := (inner_norm_real_norm hC).
Local Notation T := (inner_metric_space hX).
Local Notation TW := (inner_metric_space hC).
Local Notation Dp := (regularity_partial hC).
Variables (U K : set X) (t delta : R).

(** Source for [ho_size_bound]: MK2 mr:H:cited, l. 2290: a bound a of
    |u| on K and a Hölder bound h of u on K with a + t^delta h <= B. *)
Definition ho_size_bound (u : X -> W) (B : R) : Prop :=
  exists a h : R, 0 <= a /\ (forall x, K x -> NW (u x) <= a) /\
    is_holder_bound (K : set T) (u : T -> TW) delta h /\
    a + real_power t delta * h <= B.

(** Source for [ho_order_bound]: MK2 lem:ho:tower, ll. 2672–2700, with
    Federer 3.1.11, p. 223: the order-j bound B of u on (U, K) with
    weight t; the order-(j+1) bound B requires class 1 and the
    order-j bound B / t of every partial D_i u. *)
Fixpoint ho_order_bound (j : nat) (u : X -> W) (B : R) {struct j} : Prop :=
  ho_size_bound u B /\
  match j with
  | 0 => norm_class GX GW U u 0
  | j'.+1 => norm_class GX GW U u 1 /\
    forall i : 'I_m, ho_order_bound j' (Dp U u [:: i]) (B / t)
  end.

(** Source for [ho_size_bound_ge0]: MK2 mr:H:cited, l. 2290: a size
    bound is nonnegative. *)
Lemma ho_size_bound_ge0 (u : X -> W) (B : R) : ho_size_bound u B -> 0 <= B.
Proof.
move=> [a [h [ha [_ [[hh _] hB]]]]]; apply: le_trans hB.
by rewrite addr_ge0 // mulr_ge0 // real_power_nonnegative.
Qed.

(** Source for [ho_size_bound_le]: MK2 mr:H:cited, l. 2290. *)
Lemma ho_size_bound_le (u : X -> W) (B B' : R) :
  ho_size_bound u B -> B <= B' -> ho_size_bound u B'.
Proof.
move=> [a [h [ha [hu [hh hB]]]]] hBB'; exists a, h; do !split=> //.
exact: le_trans hBB'.
Qed.

(** Source for [ho_size_bound_scaled]: MK2 mr:H:cited, l. 2290: the
    size bound B bounds the scaled norm |u|_(oo,K) + t^delta h_delta. *)
Lemma ho_size_bound_scaled (u : X -> W) (B : R) :
  ho_size_bound u B ->
  (@ho_scaled_norm R T TW NW (u : T -> TW) (K : set T) t delta <= B%:E)%E.
Proof.
move=> [a [h [ha [hu [hh hB]]]]].
have hH := holder_constant_least_finite hh.
have h1 := @ho_scaled_norm_bound R T TW NW (u : T -> TW) (K : set T) t delta
  a h hu hH.
by apply: le_trans h1 _; rewrite lee_fin.
Qed.

(** Source for [ho_size_bound_agree]: Federer 5.2.1, p. 532: the size
    bound depends only on the values on K. *)
Lemma ho_size_bound_agree (u v : X -> W) (B : R) :
  (forall x, K x -> u x = v x) -> ho_size_bound u B -> ho_size_bound v B.
Proof.
move=> huv [a [h [ha [hu [[hh0 hh] hB]]]]]; exists a, h; do !split=> //.
- by move=> x hx; rewrite -huv //; exact: hu.
- by move=> x y hx hy; rewrite -!huv //; exact: hh.
Qed.

(** Source for [ho_order_bound_size]: the size part of the order-j
    bound. *)
Lemma ho_order_bound_size j (u : X -> W) (B : R) :
  ho_order_bound j u B -> ho_size_bound u B.
Proof. by case: j=> [|j] []. Qed.

(** Source for [ho_order_bound_ge0]: an order bound is nonnegative. *)
Lemma ho_order_bound_ge0 j (u : X -> W) (B : R) :
  ho_order_bound j u B -> 0 <= B.
Proof. by move=> /ho_order_bound_size; exact: ho_size_bound_ge0. Qed.

(** Source for [ho_order_bound_le]: order bounds may be enlarged. *)
Lemma ho_order_bound_le j (u : X -> W) (B B' : R) :
  0 < t -> ho_order_bound j u B -> B <= B' -> ho_order_bound j u B'.
Proof.
move=> ht; elim: j u B B'=> [|j ih] u B B' [hs hr] hBB'.
  by split=> //; exact: ho_size_bound_le hBB'.
split; first exact: ho_size_bound_le hBB'.
case: hr=> h1 hi; split=> // i; apply: ih (hi i) _.
by rewrite ler_pM2r ?invr_gt0.
Qed.

(** Source for [ho_order_bound_class]: Federer 3.1.11, p. 223, and
    5.2.15, p. 558 ([regularity_class_succ]): an order-j bound
    includes the class j on U. *)
Lemma ho_order_bound_class j (u : X -> W) (B : R) :
  ho_order_bound j u B -> norm_class GX GW U u j.
Proof.
elim: j u B=> [|j ih] u B [_ hr] //.
case: hr=> h1 hi; apply: regularity_class_succ=> // i.
exact: ih (hi i).
Qed.

(** Source for [ho_order_bound_lower]: an order-(j+1) bound is an
    order-j bound. *)
Lemma ho_order_bound_lower j (u : X -> W) (B : R) :
  ho_order_bound j.+1 u B -> ho_order_bound j u B.
Proof.
elim: j u B=> [|j ih] u B [hs [h1 hi]].
  by split=> //; exact: norm_class_lower h1.
by split=> //; split=> // i; exact: ih (hi i).
Qed.

(** Source for [ho_order_bound_lower_le]: an order-j' bound is an
    order-j bound for j <= j'. *)
Lemma ho_order_bound_lower_le j j' (u : X -> W) (B : R) :
  (j <= j')%N -> ho_order_bound j' u B -> ho_order_bound j u B.
Proof.
move=> /subnK <-; elim: (j' - j)%N=> [|d ih] h //.
by apply: ih; rewrite addSn in h; exact: ho_order_bound_lower.
Qed.

(** Source for [ho_order_bound_partial]: Federer 3.1.11, p. 223: the
    partial D_i u has the order-j bound B / t. *)
Lemma ho_order_bound_partial j (u : X -> W) (B : R) (i : 'I_m) :
  ho_order_bound j.+1 u B -> ho_order_bound j (Dp U u [:: i]) (B / t).
Proof. by move=> [_ [_ hi]]; exact: hi. Qed.

(** Source for [ho_order_bound_agree]: Federer 3.1.1, p. 209, and
    3.1.11, p. 223: order bounds depend only on the values on U, for
    K in U. *)
Lemma ho_order_bound_agree j (u v : X -> W) (B : R) :
  K `<=` U -> (forall x, U x -> u x = v x) ->
  ho_order_bound j u B -> ho_order_bound j v B.
Proof.
move=> hKU; elim: j u v B=> [|j ih] u v B huv [hs hr].
  split; first by apply: ho_size_bound_agree hs=> x hx; exact/huv/hKU.
  exact: norm_class_domain_agreement huv hr.
split; first by apply: ho_size_bound_agree hs=> x hx; exact/huv/hKU.
case: hr=> h1 hi; split; first exact: norm_class_domain_agreement huv h1.
move=> i; apply: ih (hi i)=> x hx.
exact: regularity_partial_agree.
Qed.

(** Source for [ho_holder_bound_add]: Federer 5.2.1, p. 532, with the
    triangle inequality of 1.7.1, p. 28. *)
Lemma ho_holder_bound_add (u v : X -> W) (hu hv : R) :
  is_holder_bound (K : set T) (u : T -> TW) delta hu ->
  is_holder_bound (K : set T) (v : T -> TW) delta hv ->
  is_holder_bound (K : set T) ((fun x => u x + v x) : T -> TW) delta
    (hu + hv).
Proof.
move=> [hu0 hhu] [hv0 hhv]; split; first exact: addr_ge0.
move=> x y hx hy; rewrite !inner_metric_distanceE.
have -> : u x + v x - (u y + v y) = (u x - u y) + (v x - v y).
  by rewrite opprD addrACA.
apply: le_trans (inner_norm_triangle hC _ _) _; rewrite mulrDl.
by apply: lerD; rewrite -inner_metric_distanceE; [exact: hhu|exact: hhv].
Qed.

(** Source for [ho_size_bound_add]: MK2 mr:H:cited, l. 2290. *)
Lemma ho_size_bound_add (u v : X -> W) (Bu Bv : R) :
  ho_size_bound u Bu -> ho_size_bound v Bv ->
  ho_size_bound (fun x => u x + v x) (Bu + Bv).
Proof.
move=> [a [h [ha [hu [hh hB]]]]] [a' [h' [ha' [hv [hh' hB']]]]].
exists (a + a'), (h + h'); split; first exact: addr_ge0.
split.
  move=> x hx; apply: le_trans (inner_norm_triangle hC _ _) _.
  by apply: lerD; [exact: hu|exact: hv].
split; first exact: ho_holder_bound_add.
by rewrite mulrDr addrACA; exact: lerD.
Qed.

(** Source for [ho_partial_add]: Federer 3.1.1, p. 210, and 3.1.11,
    p. 223: D_i (u + v) = D_i u + D_i v on U. *)
Lemma ho_partial_add (u v : X -> W) (i : 'I_m) a :
  (forall y, U y -> norm_domain_interior NX U y) ->
  norm_class GX GW U u 1 -> norm_class GX GW U v 1 -> U a ->
  Dp U (fun y => u y + v y) [:: i] a = Dp U u [:: i] a + Dp U v [:: i] a.
Proof.
move=> hU hu hv ha.
pose f := fun q : bool => if q then u else v.
have hf q : norm_class GX GW U (f q) 1 by case: q.
have := @regularity_partial_sum R m W C hC bool U f i a hU hf ha.
rewrite big_bool /=.
have -> : (fun y => \sum_(q : bool) f q y) = (fun y => u y + v y).
  by apply: funext=> y; rewrite big_bool.
by [].
Qed.

(** Source for [ho_order_bound_add]: MK2 lem:ho:tower, proof,
    l. 2700, with Federer 3.1.11, p. 223: order bounds add. *)
Lemma ho_order_bound_add j (u v : X -> W) (Bu Bv : R) :
  0 < t -> K `<=` U -> (forall y, U y -> norm_domain_interior NX U y) ->
  ho_order_bound j u Bu -> ho_order_bound j v Bv ->
  ho_order_bound j (fun x => u x + v x) (Bu + Bv).
Proof.
move=> ht hKU hU; elim: j u v Bu Bv=> [|j ih] u v Bu Bv [hsu hru] [hsv hrv].
  by split; [exact: ho_size_bound_add|exact: norm_class_add].
split; first exact: ho_size_bound_add.
case: hru=> hu1 hui; case: hrv=> hv1 hvi.
split; first exact: norm_class_add.
move=> i; rewrite mulrDl.
apply: (@ho_order_bound_agree j (fun x => Dp U u [:: i] x + Dp U v [:: i] x)
  _ _ hKU); last exact: ih (hui i) (hvi i).
by move=> x hx; rewrite ho_partial_add.
Qed.

(** Source for [ho_partial_zero]: Federer 3.1.1, p. 210: the partials
    of the zero map vanish on U. *)
Lemma ho_partial_zero (i : 'I_m) a :
  (forall y, U y -> norm_domain_interior NX U y) -> U a ->
  Dp U (fun _ => 0 : W) [:: i] a = 0.
Proof.
move=> hU ha.
have h0 : norm_class GX GW U (fun _ => 0 : W) 1.
  exact: norm_class_constant.
transitivity (Dp U (fun y => (0 : R) *: (fun _ => 0 : W) y) [:: i] a).
  by congr (Dp U _ [:: i] a); apply: funext=> y; rewrite scale0r.
by rewrite (regularity_partial_scale 0 i h0 ha) scale0r.
Qed.

(** Source for [ho_order_bound_zero]: the zero map has every order
    bound 0. *)
Lemma ho_order_bound_zero j :
  0 < t -> K `<=` U -> (forall y, U y -> norm_domain_interior NX U y) ->
  ho_order_bound j (fun _ => 0 : W) 0.
Proof.
move=> ht hKU hU; elim: j=> [|j ih].
  split; last exact: norm_class_constant.
  exists 0, 0; do !split=> //.
  - by move=> x _; rewrite inner_norm0.
  - by move=> x y _ _; rewrite inner_metric_distanceE subr0 inner_norm0 mul0r.
  - by rewrite mulr0 addr0.
split.
  exists 0, 0; do !split=> //.
  - by move=> x _; rewrite inner_norm0.
  - by move=> x y _ _; rewrite inner_metric_distanceE subr0 inner_norm0 mul0r.
  - by rewrite mulr0 addr0.
split; first exact: norm_class_constant.
move=> i; rewrite mul0r; apply: ho_order_bound_agree ih=> // x hx.
by rewrite ho_partial_zero.
Qed.

(** Source for [ho_order_bound_sum]: MK2 lem:ho:tower, proof, l. 2700:
    order bounds of a finite sum. *)
Lemma ho_order_bound_sum (I : Type) j (r : seq I) (f : I -> X -> W)
    (Bf : I -> R) :
  0 < t -> K `<=` U -> (forall y, U y -> norm_domain_interior NX U y) ->
  (forall q, ho_order_bound j (f q) (Bf q)) ->
  ho_order_bound j (fun x => \sum_(q <- r) f q x) (\sum_(q <- r) Bf q).
Proof.
move=> ht hKU hU; move=> hf; elim: r=> [|q r ih].
  rewrite big_nil.
  apply: ho_order_bound_agree (ho_order_bound_zero j ht hKU hU)=> //.
  by move=> x _; rewrite big_nil.
rewrite big_cons.
apply: (@ho_order_bound_agree j (fun x => f q x + \sum_(q0 <- r) f q0 x))=> //.
  by move=> x _; rewrite big_cons.
by apply: ho_order_bound_add=> //; exact: ih.
Qed.

(** Source for [ho_size_bound_scale]: MK2 mr:H:cited, l. 2290. *)
Lemma ho_size_bound_scale (u : X -> W) (c B : R) :
  ho_size_bound u B -> ho_size_bound (fun x => c *: u x) (`|c| * B).
Proof.
move=> [a [h [ha [hu [[hh0 hh] hB]]]]].
exists (`|c| * a), (`|c| * h); split; first exact: mulr_ge0.
split; first by move=> x hx; rewrite inner_normZ ler_wpM2l // hu.
split.
  split; first exact: mulr_ge0.
  move=> x y hx hy; rewrite inner_metric_distanceE -scalerBr inner_normZ.
  by rewrite -mulrA ler_wpM2l // -inner_metric_distanceE; exact: hh.
by rewrite mulrCA -mulrDr ler_wpM2l.
Qed.

(** Source for [ho_order_bound_scale]: Federer 3.1.1, p. 210: order
    bounds of c u. *)
Lemma ho_order_bound_scale j (u : X -> W) (c B : R) :
  0 < t -> K `<=` U ->
  ho_order_bound j u B -> ho_order_bound j (fun x => c *: u x) (`|c| * B).
Proof.
move=> ht hKU; elim: j u B=> [|j ih] u B [hs hr].
  by split; [exact: ho_size_bound_scale|exact: norm_class_scale].
split; first exact: ho_size_bound_scale.
case: hr=> h1 hi; split; first exact: norm_class_scale.
move=> i; rewrite -mulrA.
apply: (@ho_order_bound_agree j (fun x => c *: Dp U u [:: i] x) _ _ hKU);
  last exact: ih (hi i).
by move=> x hx; rewrite (regularity_partial_scale c i h1 hx).
Qed.
End HoOrderBound.

Section HoOrderBoundProducts.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation hS := (scalar_inner_productP R).
Local Notation GSi := (inner_norm_real_norm hS).
Local Notation GS := (@scalar_absolute_value_norm R).
Variables (U K : set X) (t delta : R).

(** Source for [ho_order_bound_hom]: Federer 3.1.1, p. 210, and
    3.1.11, p. 223: a bounded linear map L with |L w| <= c |w| maps an
    order-j bound B to the order-j bound c B. *)
Lemma ho_order_bound_hom (W1 W2 : lmodType R) (C1 : W1 -> W1 -> R)
    (C2 : W2 -> W2 -> R) (hC1 : is_inner_product C1)
    (hC2 : is_inner_product C2) (L : Hom W1 W2) (c : R) j (u : X -> W1)
    (B : R) :
  0 < t -> K `<=` U -> 0 <= c ->
  (forall w, inner_norm hC2 (L w) <= c * inner_norm hC1 w) ->
  ho_order_bound hC1 U K t delta j u B ->
  ho_order_bound hC2 U K t delta j (fun x => L (u x)) (c * B).
Proof.
move=> ht hKU hc hLc.
have hL : norm_bounded_linear (inner_norm hC1) (inner_norm hC2) L.
  by exists c.
have hsize (v : X -> W1) (B' : R) :
    ho_size_bound hC1 K t delta v B' ->
    ho_size_bound hC2 K t delta (fun x => L (v x)) (c * B').
  move=> [a [h [ha [hv [[hh0 hh] hB]]]]].
  exists (c * a), (c * h); split; first exact: mulr_ge0.
  split; first by move=> x hx; apply: le_trans (hLc _) _; rewrite ler_wpM2l
    // hv.
  split.
    split; first exact: mulr_ge0.
    move=> x y hx hy; rewrite inner_metric_distanceE.
    have -> : L (v x) - L (v y) = L (v x - v y).
      by rewrite -!hom_as_linearE raddfB.
    apply: le_trans (hLc _) _; rewrite -mulrA ler_wpM2l //.
    by rewrite -inner_metric_distanceE; exact: hh.
  by rewrite mulrCA -mulrDr ler_wpM2l.
elim: j u B=> [|j ih] u B [hs hr].
  split; first exact: hsize.
  exact: norm_class_postcompose_linear hL hr.
split; first exact: hsize.
case: hr=> h1 hi; split; first exact: norm_class_postcompose_linear hL h1.
move=> i; rewrite -mulrA.
apply: (@ho_order_bound_agree R m W2 C2 hC2 U K t delta j
  (fun x => L (regularity_partial hC1 U u [:: i] x)) _ _ hKU);
  last exact: ih (hi i).
by move=> x hx; rewrite (regularity_partial_hom i hL h1 hx).
Qed.

(** Source for [ho_size_bound_product]: MK2 (eq:hnorm:mult), l. 2296,
    for a real factor and a vector: size bounds multiply. *)
Lemma ho_size_bound_product (W : lmodType R) (C : W -> W -> R)
    (hC : is_inner_product C) (u : X -> R^o) (h : X -> W) (Bu Bh : R) :
  ho_size_bound hS K t delta u Bu -> ho_size_bound hC K t delta h Bh ->
  ho_size_bound hC K t delta (fun x => u x *: h x) (Bu * Bh).
Proof.
move=> [a [ha [ha0 [hau [hha hBu]]]]] [b [hb [hb0 [hbh [hhb hBh]]]]].
have hbeta (r : R^o) (w : W) :
    inner_norm hC (r *: w) <= 1 * inner_norm hS r * inner_norm hC w.
  by rewrite inner_normZ scalar_inner_normE mul1r.
have hP := @ho_holder_bound_product R T R^o W W _ _ _ hS hC hC
  (fun (r : R^o) (w : W) => r *: w) 1 (fun a a' b => scalerBl a a' b)
  (fun a b b' => scalerBr a b b') hbeta ler01 (K : set T) u h delta a ha b hb
  ha0 hb0 hau hha hbh hhb.
have [ha00 _] := hha; have [hb00 _] := hhb.
exists (a * b), (1 * (a * hb + ha * b)); split; first exact: mulr_ge0.
split.
  move=> x hx; rewrite inner_normZ -scalar_inner_normE.
  by apply: ler_pM; rewrite ?inner_norm_nonnegative // ?hau ?hbh.
split=> //.
have hp := real_power_nonnegative t delta.
apply: le_trans (_ : (a + real_power t delta * ha) *
  (b + real_power t delta * hb) <= _); last first.
  apply: ler_pM=> //; first by rewrite addr_ge0 // mulr_ge0.
  by rewrite addr_ge0 // mulr_ge0.
rewrite mul1r; set p := real_power t delta.
have hpp : 0 <= p * p * ha * hb by rewrite !mulr_ge0.
have -> : (a + p * ha) * (b + p * hb) =
    a * b + p * (a * hb + ha * b) + p * p * ha * hb by ring.
by rewrite lerDl.
Qed.

(** Source for [ho_order_bound_product]: Federer 3.1.11, pp. 220–222
    (product rule), and MK2 (eq:hnorm:mult), l. 2296: the product of
    a real map with the order-j bound B_u and a vector map with the
    order-j bound B_h has the order-j bound 2^j B_u B_h. *)
Lemma ho_order_bound_product (W : lmodType R) (C : W -> W -> R)
    (hC : is_inner_product C) j (u : X -> R^o) (h : X -> W) (Bu Bh : R) :
  0 < t -> K `<=` U -> (forall y, U y -> norm_domain_interior NX U y) ->
  ho_order_bound hS U K t delta j u Bu ->
  ho_order_bound hC U K t delta j h Bh ->
  ho_order_bound hC U K t delta j (fun x => u x *: h x) (2 ^+ j * Bu * Bh).
Proof.
move=> ht hKU hU.
elim: j u h Bu Bh=> [|j ih] u h Bu Bh hu hh.
  case: hu=> hsu hru; case: hh=> hsh hrh.
  split; first by rewrite expr0 mul1r; exact: ho_size_bound_product.
  apply: norm_class_scalar_product=> //.
  by apply/(regularity_scalar_class GX); exact: hru.
have hBu := ho_order_bound_ge0 hu; have hBh := ho_order_bound_ge0 hh.
have hu0 := ho_order_bound_lower hu; have hh0 := ho_order_bound_lower hh.
case: hu=> hsu [hu1 hui]; case: hh=> hsh [hh1 hhi].
split.
  apply: ho_size_bound_le (ho_size_bound_product hsu hsh) _.
  have h2 : 1 <= 2 ^+ j.+1 :> R by rewrite exprn_ege1 // ler1n.
  by rewrite -mulrA ler_peMl ?mulr_ge0.
split.
  apply: norm_class_scalar_product=> //.
  by apply/(regularity_scalar_class GX); exact: hu1.
move=> i.
have e1 : 2 ^+ j.+1 * Bu * Bh / t =
    2 ^+ j * (Bu / t) * Bh + 2 ^+ j * Bu * (Bh / t).
  by rewrite exprS; field; rewrite gt_eqF.
rewrite e1.
apply: (@ho_order_bound_agree R m W C hC U K t delta j
  (fun x => regularity_partial hS U u [:: i] x *: h x +
    u x *: regularity_partial hC U h [:: i] x))=> //.
  by move=> x hx; rewrite regularity_partial_product.
apply: ho_order_bound_add=> //.
  exact: ih (hui i) hh0.
exact: ih hu0 (hhi i).
Qed.
End HoOrderBoundProducts.
