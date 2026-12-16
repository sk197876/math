(** Menne (2012), proof of Lemma 5.7(7), pp. 30–32: the elementary
    geometry of the cylinders C(T, a, ρ, δ_4 ρ) used in the proof, for a
    pair of orthogonal projections p, q with T = im p^* and p ∘ q^* = 0
    ([menne_3_14_projections]).

    The cylinder C(T, a, ρ, δ_4 ρ) is closed; it lies in C(T, 0, r, h) if
    a ∈ C(T, 0, r, h), ρ ≤ r − |p(a)| and |q(a)| + δ_4 ρ ≤ h, and its
    points z satisfy |z − a|^2 ≤ 2ρ^2 if δ_4 ≤ 1, whence the closed balls
    of radius ρ/16 about them lie in B(a, 3ρ/2). The union of the open
    balls U(x, r) over x ∈ X is open. Finally, the inclusion

      U(τ_{p^*(ζ−η)}(ξ), t) ∩ {κ : |p(κ − ξ)| > s|κ − ξ|}
        ⊂ C(T, a, ρ, δ_4 ρ) ∩ p^{-1}[B(ζ, t)]

    of Menne (2012), p. 31, holds whenever p(ξ) = η, |ζ − η| ≤ t ≤ ρ,
    B(ζ, t) ⊂ B(p(a), ρ), |q(ξ − a)| ≤ δ_4 ρ/2 and
    (s^{-2} − 1)^{1/2} ≤ δ_4/4; the last condition is written
    1 ≤ s^2 (1 + (δ_4/4)^2). Menne takes η in the open ball U(ζ, t); the
    closed ball suffices. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricClosedBalls CoveringFamilyUP NormMetricScaleContinuity.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import MultilayerStatements ApproximationStatement.
From Menne2012 Require Import ProjectionPairGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [menne_ball_union_open]: Menne (2010), 3.6, 3.11 and 3.12:
    ⋃_{x ∈ X} U(x, r) is open. Supporting lemma. *)
Lemma menne_ball_union_open (R : realType) (n m : nat)
    (Xs : set (inner_metric_space (@euclidean_inner_productP R (n + m)))) (r : R) :
  open (menne_ball_union Xs r).
Proof. by apply: bigcup_open=> x _; exact: metric_open_ball_open. Qed.

(** Source for [menne_ball_union_mono]: Menne (2010), 3.6:
    X ⊂ Y implies ⋃_{x ∈ X} U(x, r) ⊂ ⋃_{y ∈ Y} U(y, r). Supporting
    lemma. *)
Lemma menne_ball_union_mono (R : realType) (n m : nat)
    (Xs Ys : set (inner_metric_space (@euclidean_inner_productP R (n + m)))) (r : R) :
  Xs `<=` Ys -> menne_ball_union Xs r `<=` menne_ball_union Ys r.
Proof. by move=> sub z [x hx hz]; exists x=> //; exact: sub. Qed.

(** Source for [euclidean_norm_triangle]: Federer 1.7.1, p. 22:
    |x + y| ≤ |x| + |y|. Supporting lemma. *)
Lemma euclidean_norm_triangle (R : realType) (n : nat) (x y : R_n R n) :
  inner_norm (@euclidean_inner_productP R n) (x + y) <=
    inner_norm (@euclidean_inner_productP R n) x +
      inner_norm (@euclidean_inner_productP R n) y.
Proof.
have := @metric_triangle R (inner_metric_space (@euclidean_inner_productP R n)) (x + y) y 0.
by rewrite !inner_metric_distanceE addrK !subr0.
Qed.

(** Source for [euclidean_normB]: Federer 1.7.1, p. 22: |x − y| = |y − x|.
    Supporting lemma. *)
Lemma euclidean_normB (R : realType) (n : nat) (x y : R_n R n) :
  inner_norm (@euclidean_inner_productP R n) (x - y) =
    inner_norm (@euclidean_inner_productP R n) (y - x).
Proof. by rewrite -[LHS]inner_normN opprB. Qed.

Section Lemma57Geometry.
Variables (R : realType) (m k : nat).
Local Notation E := (R_n R (m + k)).
Local Notation P := (@euclidean_inner_productP R (m + k)).
Local Notation X := (inner_metric_space P).
Local Notation Xm := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Xk := (inner_metric_space (@euclidean_inner_productP R k)).
Local Notation N := (inner_norm P).
Local Notation Nm := (inner_norm (@euclidean_inner_productP R m)).
Local Notation Nk := (inner_norm (@euclidean_inner_productP R k)).
Local Notation G := (projection_grassmann R (m + k) m).
Variables (T : G) (p : Hom E (R_n R m)) (q : Hom E (R_n R k)).
Local Notation Tm := (set_val T : Hom E E).
Hypothesis projections : menne_3_14_projections T p q.

(** Source for [menne_projection_distance]: Menne (2012), 2.6, p. 9:
    |p(x) − p(y)| ≤ |x − y| and |q(x) − q(y)| ≤ |x − y|. Supporting
    lemma. *)
Lemma menne_projection_distance (x y : X) :
  mdist (p x : Xm) (p y : Xm) <= mdist x y /\ mdist (q x : Xk) (q y : Xk) <= mdist x y.
Proof.
rewrite !inner_metric_distanceE -!linearB.
exact: menne_projection_contract projections (x - y).
Qed.

(** Source for [menne_projection_distanceE]: Menne (2012), 2.6, p. 9:
    |p(a) − p(z)| = |p(z − a)| and |q(a) − q(z)| = |q(z − a)|.
    Supporting lemma. *)
Lemma menne_projection_distanceE (a z : X) :
  mdist (p a : Xm) (p z : Xm) = Nm (p (z - a)) /\ mdist (q a : Xk) (q z : Xk) = Nk (q (z - a)).
Proof.
by rewrite !inner_metric_distanceE -!linearB -(opprB z a) !linearN !inner_normN.
Qed.

(** Source for [menne_cylinder_closed]: Menne (2012), 2.6, p. 9: for
    0 ≤ h < ∞ the cylinder C(T, a, ρ, h) = p^{-1}[B(p(a), ρ)] ∩
    q^{-1}[B(q(a), h)] is closed. Supporting lemma. *)
Lemma menne_cylinder_closed (a : X) (rho h : R) : closed (menne_cylinder T a rho h%:E).
Proof.
have continuous_p : continuous (fun z : X => (p z : Xm)).
  apply: (@metric_fixed_lipschitz_continuous R X Xm _ 1 ler01)=> x y.
  by rewrite mul1r; exact: (menne_projection_distance x y).1.
have continuous_q : continuous (fun z : X => (q z : Xk)).
  apply: (@metric_fixed_lipschitz_continuous R X Xk _ 1 ler01)=> x y.
  by rewrite mul1r; exact: (menne_projection_distance x y).2.
have -> : menne_cylinder T a rho h%:E =
    (fun z : X => (p z : Xm)) @^-1` metric_closed_ball (p a : Xm) rho `&`
    (fun z : X => (q z : Xk)) @^-1` metric_closed_ball (q a : Xk) h.
  apply/seteqP; split=> z.
    move=> /(menne_cylinder_projections projections) [hp hq].
    rewrite lee_fin in hq.
    have [dp dq] := menne_projection_distanceE a z.
    split; [change (mdist (p a : Xm) (p z : Xm) <= rho) |
      change (mdist (q a : Xk) (q z : Xk) <= h)].
      by rewrite dp.
    by rewrite dq.
  move=> [hp hq]; apply/(menne_cylinder_projections projections).
  have [dp dq] := menne_projection_distanceE a z.
  have hp' : mdist (p a : Xm) (p z : Xm) <= rho := hp.
  have hq' : mdist (q a : Xk) (q z : Xk) <= h := hq.
  by rewrite dp in hp'; rewrite dq in hq'; rewrite lee_fin.
apply: closedI.
  apply: preimage_closed; last exact: metric_closed_ball_closed.
  by move=> z _; exact: continuous_p.
apply: preimage_closed; last exact: metric_closed_ball_closed.
by move=> z _; exact: continuous_q.
Qed.

(** Source for [menne2012_5_7_cylinder_sub]: Menne (2012), 5.7(6)(7),
    p. 28: if ρ ≤ r − |p(a)| and |q(a)| + δ_4 ρ ≤ h, then
    C(T, a, ρ, δ_4 ρ) ⊂ C(T, 0, r, h). Supporting lemma. *)
Lemma menne2012_5_7_cylinder_sub (r : R) (h : \bar R) (a : X) (rho delta4 : R) :
  rho <= r - Nm (p a) -> ((Nk (q a) + delta4 * rho)%:E <= h)%E ->
  menne_cylinder T a rho (delta4 * rho)%:E `<=` menne_cylinder T 0 r h.
Proof.
move=> rho_r height z /(menne_cylinder_projections projections) [hp hq].
apply/(menne_cylinder_projections projections); rewrite subr0.
have -> : p z = p (z - a) + p a by rewrite -linearD /= subrK.
have -> : q z = q (z - a) + q a by rewrite -linearD /= subrK.
split.
  have := euclidean_norm_triangle (p (z - a)) (p a); lra.
apply: le_trans height; rewrite lee_fin; rewrite lee_fin in hq.
have := euclidean_norm_triangle (q (z - a)) (q a); lra.
Qed.

(** Source for [menne2012_5_7_cylinder_square]: Menne (2012), 2.6,
    p. 9: if 0 ≤ δ_4 ≤ 1 and z ∈ C(T, a, ρ, δ_4 ρ), then
    |z − a|^2 ≤ 2ρ^2. Supporting lemma. *)
Lemma menne2012_5_7_cylinder_square (a z : X) (rho delta4 : R) :
  0 <= delta4 <= 1 -> 0 <= rho -> menne_cylinder T a rho (delta4 * rho)%:E z ->
  N (z - a) ^+ 2 <= 2 * rho ^+ 2.
Proof.
move=> /andP [d0 d1] rho0 /(menne_cylinder_projections projections) [hp hq].
rewrite lee_fin in hq.
have [_ _ ->] := menne_projection_norms projections (z - a).
have p0 := inner_norm_nonnegative (@euclidean_inner_productP R m) (p (z - a)).
have q0 := inner_norm_nonnegative (@euclidean_inner_productP R k) (q (z - a)).
have hq' : Nk (q (z - a)) <= rho by apply: le_trans hq _; rewrite ler_piMl.
have sp : Nm (p (z - a)) ^+ 2 <= rho ^+ 2 by rewrite lerXn2r // nnegrE.
have sq : Nk (q (z - a)) ^+ 2 <= rho ^+ 2 by rewrite lerXn2r // nnegrE.
lra.
Qed.

(** Source for [menne2012_5_7_cylinder_ball]: Menne (2012), proof of
    5.7(7), p. 31: if 0 ≤ δ_4 ≤ 1, z ∈ C(T, a, ρ, δ_4 ρ) and
    |w − z| ≤ ρ/16, then |w − a| ≤ 3ρ/2. Supporting lemma. *)
Lemma menne2012_5_7_cylinder_ball (a z w : X) (rho delta4 : R) :
  0 <= delta4 <= 1 -> 0 <= rho -> menne_cylinder T a rho (delta4 * rho)%:E z ->
  mdist z w <= rho / 16 -> mdist a w <= 3 * rho / 2.
Proof.
move=> hd rho0 hz hw.
have square := menne2012_5_7_cylinder_square hd rho0 hz.
have za : mdist a z <= 23 * rho / 16.
  rewrite inner_metric_distanceE euclidean_normB.
  have n0 := inner_norm_nonnegative P (z - a).
  rewrite leNgt; apply/negP=> big.
  have : (23 * rho / 16) ^+ 2 < N (z - a) ^+ 2.
    by rewrite ltrXn2r // ?nnegrE; lra.
  nra.
have := metric_triangle a z w; lra.
Qed.

(** Source for [menne2012_5_7_cone_inclusion]: Menne (2012), proof of
    5.7(7), p. 31: if p(ξ) = η, p(v) = ζ − η, |ζ − η| ≤ t ≤ ρ,
    B(ζ, t) ⊂ B(p(a), ρ), |q(ξ − a)| ≤ δ_4 ρ/2, 0 ≤ s and
    1 ≤ s^2 (1 + (δ_4/4)^2), then
    U(ξ + v, t) ∩ {κ : |T(κ − ξ)| > s|κ − ξ|} ⊂
    C(T, a, ρ, δ_4 ρ) ∩ p^{-1}[B(ζ, t)]. *)
Lemma menne2012_5_7_cone_inclusion (a xi v : X) (zeta eta : Xm) (rho t delta4 s : R) :
  0 <= s -> 1 <= s ^+ 2 * (1 + (delta4 / 4) ^+ 2) -> 0 <= delta4 ->
  t <= rho -> mdist zeta eta <= t ->
  metric_closed_ball zeta t `<=` metric_closed_ball (p a : Xm) rho ->
  p xi = eta -> p v = zeta - eta -> Nk (q (xi - a)) <= delta4 * rho / 2 ->
  menne_cone_part T s xi (xi + v) t `<=`
    menne_cylinder T a rho (delta4 * rho)%:E `&`
      (fun z : X => (p z : Xm)) @^-1` metric_closed_ball zeta t.
Proof.
move=> s0 s_cone d0 t_rho zeta_eta base_sub p_xi p_v q_xi y [y_ball y_cone].
have p_y : p y - zeta = p (y - (xi + v)).
  by rewrite linearB linearD /= p_xi p_v (addrC eta) subrK.
have y_zeta : mdist zeta (p y : Xm) <= t.
  rewrite inner_metric_distanceE euclidean_normB p_y.
  apply: le_trans (ltW y_ball).
  rewrite inner_metric_distanceE euclidean_normB.
  exact: (menne_projection_contract projections _).1.
split; last exact: y_zeta.
have y_a : mdist (p a : Xm) (p y : Xm) <= rho := base_sub _ y_zeta.
apply/(menne_cylinder_projections projections); split.
  by move: y_a; rewrite (menne_projection_distanceE a y).1.
rewrite lee_fin.
have [hT _ hN] := menne_projection_norms projections (y - xi).
rewrite hT in y_cone.
have p_bound : Nm (p (y - xi)) <= 2 * t.
  have -> : p (y - xi) = (p y - zeta) + (zeta - eta).
    by rewrite linearB /= p_xi addrA subrK.
  apply: le_trans (euclidean_norm_triangle _ _) _.
  have h1 : Nm (p y - zeta) <= t.
    by move: y_zeta; rewrite inner_metric_distanceE euclidean_normB.
  have h2 : Nm (zeta - eta) <= t by move: zeta_eta; rewrite inner_metric_distanceE.
  lra.
have q_bound : Nk (q (y - xi)) <= delta4 / 4 * Nm (p (y - xi)).
  have n0 := inner_norm_nonnegative P (y - xi).
  have p0 := inner_norm_nonnegative (@euclidean_inner_productP R m) (p (y - xi)).
  have q0 := inner_norm_nonnegative (@euclidean_inner_productP R k) (q (y - xi)).
  have c0 : 0 <= delta4 / 4 by rewrite divr_ge0.
  have s_pos : 0 < s.
    rewrite lt_def s0 andbT; apply/negP=> /eqP s_zero.
    by move: s_cone; rewrite s_zero expr0n /= mul0r ler10.
  have sq : (s * N (y - xi)) ^+ 2 <= Nm (p (y - xi)) ^+ 2.
    by rewrite lerXn2r ?nnegrE ?mulr_ge0 // ltW.
  rewrite exprMn hN in sq.
  have e1 : Nm (p (y - xi)) ^+ 2 <=
      Nm (p (y - xi)) ^+ 2 * (s ^+ 2 * (1 + (delta4 / 4) ^+ 2)).
    by rewrite -[X in X <= _]mulr1; apply: ler_wpM2l; [exact: sqr_ge0 | exact: s_cone].
  have h1 : s ^+ 2 * Nk (q (y - xi)) ^+ 2 <= s ^+ 2 * (delta4 / 4 * Nm (p (y - xi))) ^+ 2.
    rewrite exprMn; nra.
  have s2 : 0 < s ^+ 2 by exact: exprn_gt0.
  rewrite ler_pM2l // in h1.
  rewrite leNgt; apply/negP=> big.
  have big2 : (delta4 / 4 * Nm (p (y - xi))) ^+ 2 < Nk (q (y - xi)) ^+ 2.
    have cp0 : 0 <= delta4 / 4 * Nm (p (y - xi)) by exact: mulr_ge0.
    nra.
  lra.
have -> : q (y - a) = q (y - xi) + q (xi - a).
  by rewrite -linearD /= addrA subrK.
apply: le_trans (euclidean_norm_triangle _ _) _.
have : delta4 / 4 * Nm (p (y - xi)) <= delta4 * rho / 2.
  have : delta4 / 4 * Nm (p (y - xi)) <= delta4 / 4 * (2 * t).
    by rewrite ler_wpM2l // divr_ge0.
  have : delta4 / 4 * (2 * t) <= delta4 * rho / 2.
    have : delta4 * t <= delta4 * rho by exact: (ler_wpM2l d0 t_rho).
    lra.
  lra.
lra.
Qed.

End Lemma57Geometry.
