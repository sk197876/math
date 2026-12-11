(** Federer (1969), 4.2.19, pp. 416-417: the composition
    g = h_1 o ... o h_k of diffeomorphisms h_i of R^n onto R^n attached to
    disjoint closed balls B(b_i, r_i), where h_i(x) = x whenever
    |x - b_i| >= r_i.  Federer infers Lip(g) <= t^-1 and
    Lip(g^-1) <= t^-1 from Lip(h_i) <= t^-1 and Lip(h_i^-1) <= t^-1.  The
    inference is proved here by gluing two Lipschitz maps across a sphere:
    a segment from a point inside U(b, r) to a point outside meets the
    sphere at a point that splits its length.  The composite also agrees
    with h_i on B(b_i, r_i) and with the identity outside the union of the
    balls, and so does its inverse with h_i^-1. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology normedtype.
From Federer Require Import Hom RealNormUP NormMetric RealMetricBackground
  NormMetricContinuity NormMetricScaleContinuity InnerConvex
  NormSegmentLevelCrossing NormDifferentialUP NormDiffeomorphismUP
  NormDiffeomorphismComposition InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct PolyhedralStraighteningZero.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralStraighteningGluing.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation U := (fun _ : X => True).

(** Source for [straightening_sphere_crossing]: supporting lemma; the
    segment from a point x of U(b, r) to a point y with |y - b| >= r meets
    the sphere {z : |z - b| = r} at a point z with
    |x - z| + |z - y| = |x - y| (intermediate value theorem, as in
    [norm_segment_level_crossing] for 4.1.29, p. 387); used for Lip(g) in
    Federer 4.2.19, p. 417. *)
Lemma straightening_sphere_crossing (b x y : X) (r : R) :
  NX (x - b) < r -> r <= NX (y - b) ->
  exists z : X, NX (z - b) = r /\ NX (x - z) + NX (z - y) = NX (x - y).
Proof.
move=> hx hy.
pose psi := fun z : XT => (NX (z - b) : R^o).
have hpsi : continuous psi.
  apply: (@metric_fixed_lipschitz_continuous R XT (real_line_metric R)
    psi 1 ler01)=> u v.
  change (`|NX (u - b) - NX (v - b)| <= 1 * NX (u - v)).
  have -> : u - v = (u - b) - (v - b) by rewrite opprB addrA subrK.
  rewrite mul1r; exact: (@real_norm_change_bound R X NX hNX).
have hS : is_inner_convex (@setT X) by [].
have [z [_ [hz hd]]] := @norm_segment_level_crossing R X NX hNX setT psi r
  x y hS hpsi I I hx hy.
by exists z; split.
Qed.

(** Source for [straightening_sphere_gluing]: supporting lemma; if w
    equals the L Lipschitz map u on U(b, r), the L Lipschitz map v on
    {x : |x - b| >= r}, and u = v on the sphere, then w is L Lipschitz;
    for x inside and y outside, |w(x) - w(y)| <= L |x - z| + L |z - y|
    = L |x - y| with z on the sphere and on the segment; used for
    Lip(g) <= t^-1 in Federer 4.2.19, p. 417. *)
Lemma straightening_sphere_gluing (L : R) (b : X) (r : R) (u v w : X -> X) :
  (forall x y, NX (u x - u y) <= L * NX (x - y)) ->
  (forall x y, NX (v x - v y) <= L * NX (x - y)) ->
  (forall x, NX (x - b) < r -> w x = u x) ->
  (forall x, r <= NX (x - b) -> w x = v x) ->
  (forall x, NX (x - b) = r -> u x = v x) ->
  forall x y, NX (w x - w y) <= L * NX (x - y).
Proof.
move=> hu hv hwu hwv huv.
have hmix x y : NX (x - b) < r -> r <= NX (y - b) ->
    NX (w x - w y) <= L * NX (x - y).
  move=> hx hy.
  have [z [hz hxz]] := straightening_sphere_crossing hx hy.
  rewrite hwu // hwv //.
  have -> : u x - v y = (u x - u z) + (v z - v y).
    by rewrite -(huv z hz) addrA subrK.
  apply: le_trans (real_seminorm_triangle hNX.1 _ _) _.
  rewrite -hxz mulrDr.
  exact: lerD (hu x z) (hv z y).
move=> x y.
case: (ltP (NX (x - b)) r)=> hx; case: (ltP (NX (y - b)) r)=> hy.
- by rewrite !hwu //; exact: hu.
- exact: hmix.
- rewrite (real_seminorm_subtract hNX.1).
  rewrite [NX (x - y)](real_seminorm_subtract hNX.1).
  exact: hmix.
- by rewrite !hwv //; exact: hv.
Qed.

(** Source for [straightening_exterior_inverse]: supporting lemma; if a
    diffeomorphism f of R^n onto R^n, with inverse f', satisfies f(x) = x
    whenever |x - b| >= r, then so does f', and f, f' map U(b, r) into
    U(b, r); used for the maps h_i of Federer 4.2.19, pp. 416-417. *)
Lemma straightening_exterior_inverse (b : X) (r : R) (f f' : X -> X) k :
  is_norm_diffeomorphism hNX hNX U U f f' k ->
  (forall x, r <= NX (x - b) -> f x = x) ->
  [/\ forall x, r <= NX (x - b) -> f' x = x,
    forall x, NX (x - b) < r -> NX (f x - b) < r &
    forall x, NX (x - b) < r -> NX (f' x - b) < r].
Proof.
move=> hD hF.
have hl : cancel f f' := fun x =>
  @norm_diffeomorphism_left_inverse R X X NX NX hNX hNX U U f f' k hD x I.
have hr : cancel f' f := fun x =>
  @norm_diffeomorphism_right_inverse R X X NX NX hNX hNX U U f f' k hD x I.
have hF' x : r <= NX (x - b) -> f' x = x.
  by move=> hx; rewrite -{1}(hF x hx) hl.
split=> // x hx.
- case: (ltP (NX (f x - b)) r)=> // hfx.
  have e : f x = x by rewrite -(hF' (f x) hfx) hl.
  by move: hx; rewrite -e ltNge hfx.
- case: (ltP (NX (f' x - b)) r)=> // hfx.
  have e : f' x = x by rewrite -(hF (f' x) hfx) hr.
  by move: hx; rewrite -e ltNge hfx.
Qed.

(** Source for [straightening_closed_ball_invariant]: supporting lemma;
    under the hypotheses of [straightening_exterior_inverse], f and f'
    map B(b, r) into B(b, r); used for Federer 4.2.19, pp. 416-417. *)
Lemma straightening_closed_ball_invariant (b : X) (r : R) (f f' : X -> X) k :
  is_norm_diffeomorphism hNX hNX U U f f' k ->
  (forall x, r <= NX (x - b) -> f x = x) ->
  forall x, NX (x - b) <= r -> NX (f x - b) <= r /\ NX (f' x - b) <= r.
Proof.
move=> hD hF x hx.
have [hF' hU hU'] := straightening_exterior_inverse hD hF.
case: (ltP (NX (x - b)) r)=> hx'.
  by split; apply: ltW; [exact: hU | exact: hU'].
by rewrite hF // hF'.
Qed.

(** Source for [straightening_composite]: the properties of
    g = h_1 o ... o h_k and of g^-1 used in Federer 4.2.19, p. 417, for
    maps f_i = h_i with inverses f'_i attached to the closed balls
    B(b_i, r_i), i < k. *)
Record straightening_composite (L : R) (k : nat) (b : nat -> X)
    (r : nat -> R) (f f' : nat -> X -> X) (g g' : X -> X) : Prop := {
  (** Source for [straightening_composite_diffeomorphism]: g is a
      diffeomorphism of class 1 of R^n onto R^n with inverse g',
      Federer 4.2.19, p. 417 (3.1.18, p. 229). *)
  straightening_composite_diffeomorphism :
    is_norm_diffeomorphism hNX hNX U U g g' 1;
  (** Source for [straightening_composite_lipschitz]: Lip(g) <= L,
      Federer 4.2.19, p. 417. *)
  straightening_composite_lipschitz :
    forall x y, NX (g x - g y) <= L * NX (x - y);
  (** Source for [straightening_composite_inverse_lipschitz]:
      Lip(g^-1) <= L, Federer 4.2.19, p. 417. *)
  straightening_composite_inverse_lipschitz :
    forall x y, NX (g' x - g' y) <= L * NX (x - y);
  (** Source for [straightening_composite_agree]: g = h_i on
      B(b_i, r_i), Federer 4.2.19, p. 417. *)
  straightening_composite_agree :
    forall i, (i < k)%N -> forall x, NX (x - b i) <= r i -> g x = f i x;
  (** Source for [straightening_composite_inverse_agree]: g^-1 = h_i^-1
      on B(b_i, r_i), Federer 4.2.19, p. 417. *)
  straightening_composite_inverse_agree :
    forall i, (i < k)%N -> forall x, NX (x - b i) <= r i -> g' x = f' i x;
  (** Source for [straightening_composite_fixed]: g(x) = x outside the
      union of the balls U(b_i, r_i), Federer 4.2.19, pp. 416-417. *)
  straightening_composite_fixed :
    forall x, (forall i, (i < k)%N -> r i <= NX (x - b i)) -> g x = x;
  (** Source for [straightening_composite_inverse_fixed]: g^-1(x) = x
      outside the union of the balls U(b_i, r_i), Federer 4.2.19,
      pp. 416-417. *)
  straightening_composite_inverse_fixed :
    forall x, (forall i, (i < k)%N -> r i <= NX (x - b i)) -> g' x = x
}.

(** Source for [straightening_composition]: Federer 4.2.19, p. 417,
    "let g = h_1 o h_2 o ... o h_k": for diffeomorphisms f_i of class 1
    of R^n onto R^n with Lip(f_i) <= L, Lip(f_i^-1) <= L, f_i(x) = x
    whenever |x - b_i| >= r_i, and disjoint closed balls B(b_i, r_i),
    the composite has the properties [straightening_composite], with
    Lip(g) <= L and Lip(g^-1) <= L for L >= 1. *)
Lemma straightening_composition (L : R) (k : nat) (b : nat -> X)
    (r : nat -> R) (f f' : nat -> X -> X) :
  1 <= L ->
  (forall i, (i < k)%N ->
    is_norm_diffeomorphism hNX hNX U U (f i) (f' i) 1) ->
  (forall i, (i < k)%N ->
    forall x y, NX (f i x - f i y) <= L * NX (x - y)) ->
  (forall i, (i < k)%N ->
    forall x y, NX (f' i x - f' i y) <= L * NX (x - y)) ->
  (forall i, (i < k)%N -> forall x, r i <= NX (x - b i) -> f i x = x) ->
  (forall i j, (i < k)%N -> (j < k)%N -> i <> j -> forall x,
    NX (x - b i) <= r i -> r j < NX (x - b j)) ->
  exists g g' : X -> X, straightening_composite L k b r f f' g g'.
Proof.
move=> hL1; elim: k=> [|k IH] hD hLf hLf' hF hDisj.
  exists (fun x => x), (fun x => x); split=> //.
  - exact: polyhedral_straightening_identity_diffeomorphism.
  - move=> x y; apply: ler_peMl=> //.
    exact: (real_seminorm_nonnegative hNX.1).
  - move=> x y; apply: ler_peMl=> //.
    exact: (real_seminorm_nonnegative hNX.1).
have [g [g' hG]] := IH (fun i hi => hD i (leqW hi))
  (fun i hi => hLf i (leqW hi)) (fun i hi => hLf' i (leqW hi))
  (fun i hi => hF i (leqW hi))
  (fun i j hi hj => hDisj i j (leqW hi) (leqW hj)).
case: hG=> hGD hGL hGL' hGA hGA' hGF hGF'.
have hk : (k < k.+1)%N := ltnSn k.
have [hFk' hUk hUk'] := straightening_exterior_inverse (hD k hk) (hF k hk).
have hne i : (i < k)%N -> i <> k by move=> hi e; move: hi; rewrite e ltnn.
have hOut x : NX (x - b k) <= r k ->
    forall i, (i < k)%N -> r i <= NX (x - b i).
  move=> hx i hi; apply: ltW.
  exact: (hDisj k i hk (leqW hi) (nesym (hne i hi)) x hx).
have hgk x : NX (x - b k) <= r k -> g x = x.
  by move=> hx; apply: hGF; exact: hOut.
have hgk' x : NX (x - b k) <= r k -> g' x = x.
  by move=> hx; apply: hGF'; exact: hOut.
have hgl : cancel g g' := fun x =>
  @norm_diffeomorphism_left_inverse R X X NX NX hNX hNX U U g g' 1 hGD x I.
have hgext x : r k <= NX (x - b k) -> r k <= NX (g x - b k).
  move=> hx; case: (ltP (NX (g x - b k)) (r k))=> // hgx.
  have e : g x = x := can_inj hgl (hgk (g x) (ltW hgx)).
  by move: hgx; rewrite e ltNge hx.
have hIn i : (i < k)%N -> forall x, NX (x - b i) <= r i ->
    r k <= NX (x - b k).
  by move=> hi x hx; apply: ltW; exact: (hDisj i k (leqW hi) hk (hne i hi)).
exists (fun x => f k (g x)), (fun x => g' (f' k x)); split.
- exact: norm_diffeomorphism_composition hGD (hD k hk).
- apply: (@straightening_sphere_gluing L (b k) (r k) (f k) g)=> //.
  + exact: hLf k hk.
  + by move=> x hx; rewrite hgk // ltW.
  + by move=> x hx; rewrite hF // hgext.
  + move=> x hx.
    have hx1 : r k <= NX (x - b k) by rewrite hx.
    have hx2 : NX (x - b k) <= r k by rewrite hx.
    by rewrite hF // hgk.
- apply: (@straightening_sphere_gluing L (b k) (r k) (f' k) g')=> //.
  + exact: hLf' k hk.
  + by move=> x hx; rewrite hgk' // ltW // hUk'.
  + by move=> x hx; rewrite hFk'.
  + move=> x hx.
    have hx1 : r k <= NX (x - b k) by rewrite hx.
    have hx2 : NX (x - b k) <= r k by rewrite hx.
    by rewrite hFk' // hgk'.
- move=> i; rewrite ltnS leq_eqVlt=> /orP [/eqP -> | hi] x hx.
    by rewrite hgk.
  rewrite (hGA i hi x hx) hF //; apply: (hIn i hi).
  exact: (straightening_closed_ball_invariant (hD i (leqW hi))
    (hF i (leqW hi)) hx).1.
- move=> i; rewrite ltnS leq_eqVlt=> /orP [/eqP -> | hi] x hx.
    rewrite hgk' //.
    exact: (straightening_closed_ball_invariant (hD k hk) (hF k hk) hx).2.
  rewrite hFk'; last exact: hIn i hi x hx.
  exact: hGA' i hi x hx.
- move=> x hx; rewrite hGF; last by move=> i hi; exact: hx i (leqW hi).
  exact: hF k hk x (hx k hk).
- move=> x hx; rewrite hFk'; last exact: hx k hk.
  by apply: hGF'=> i hi; exact: hx i (leqW hi).
Qed.
End PolyhedralStraighteningGluing.
