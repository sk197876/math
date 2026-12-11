(** Allard (1972), 2.5(1)–(3), printed p. 423; blueprint al:2.5(1) and
    rem:2.5. For a smooth m dimensional submanifold M of R^n, an open set U
    containing M with proper inclusion, and a in M, there is a unique
    symmetric bilinear map b(M; a) of Tan(M, a) × Tan(M, a) into Nor(M, a)
    with v • Dg(a)(w) = - b(M; a)(v, w) • g(a) for g in X^perp(M) and
    v, w in Tan(M, a) ([allard_2_5_1_a]); here Dg(a) is the differential at
    a of any map G agreeing with g on M near a and differentiable at a.
    For (a, S) in G_k(M), 0 <= k <= m, there is a unique h(M; a, S) in
    Nor(M, a) with (Dg(a) o pi_Tan(M,a)) • S = - g(a) • h(M; a, S) for
    g in X^perp(M), and h(M; a, S) = sum_i b(M; a)(u_i, u_i) for every
    orthonormal basis u_1, ..., u_k of im S ([allard_2_5_1_c]); the case
    S = pi_Tan(M,a) is h(M; a) of 2.5(2) ([allard_2_5_1_b]).

    The proof follows the blueprint. In a chart (W, Y, phi, psi) at a,
    b(M; a)(v, w) is the normal part of D(D psi)(phi(a))(D phi(a)(w))
    (D phi(a)(v)), which is symmetric by Federer 3.1.11, p. 219
    ([derivative_field_symmetric]); the identity comes from
    differentiating [u ↦ D psi(u)(D phi(a)(v)) • G(psi(u))], which
    vanishes near phi(a). Uniqueness uses a normal field with prescribed
    value at a, built from a smooth cutoff with compact support in U
    ([submanifold_normal_field_value]). *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets
  reals topology lra.
From Federer Require Import Hom TensorUP GrassmannAbbreviations
  EuclideanInnerProduct InnerProductUP InnerNorm InnerNormInequalities
  HilbertFormCompactness FiniteCoordinates FiniteSpans OrthonormalFamilies
  RealNormUP NormMetric TangentConeUP NormDifferentialUP NormClassOneUP
  NormRegularity NormRegularityOperations NormRegularityBilinear
  NormFiniteLinearBound NormDifferentialLinear NormDifferentialLocal
  NormDifferentialChain NormDifferentialDirectional
  NormDifferentialBilinearProduct NormClassOneNormalization
  NormSecondDifferenceUP NormSecondDifferenceEstimate
  NormSecondDifferenceSymmetry HomInner HomSpaceTopology EuclideanHomOperator
  FiniteInnerSmoothSubmanifoldUP NormBoundedLinearTopology
  CompactSupportFunctionUP SmoothCompactSet SmoothCompactCutoffUP
  SmoothCompactCutoffExistence.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardOrthogonalComplement AllardFirstVariation AllardProjectionSmooth
  AllardSubmanifoldCharts AllardSubmanifoldFields.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Symmetry.
Variable R : realType.
Variables p q : nat.
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).

(** Source for [derivative_field_symmetric]: Federer 3.1.11, p. 219: if
    D(x) = Df(x) for x in A and D is differentiable at a with differential
    B, then B(u)(v) = B(v)(u). The four-point estimate of Federer's proof
    ([norm_second_difference_estimate]) is applied to the translated map,
    and [norm_quadratic_second_remainder_symmetric] gives the symmetry. *)
Lemma derivative_field_symmetric (A : set (E p)) (f : E p -> E q)
    (D : E p -> Hom (E p) (E q)) (a : E p)
    (B : Hom (E p) (Hom (E p) (E q))) :
  (forall x, A x -> has_norm_differential (N p) (N q) A f x (D x)) ->
  has_norm_differential (N p) (@euclidean_operator_norm R p q) A D a B ->
  forall u v, B u v = B v u.
Proof.
move=> hfD hD.
suff hrem : has_norm_quadratic_second_remainder (N p) (N q) f a B.
  move=> u v.
  exact: (norm_quadratic_second_remainder_symmetric (hN p) (hN q) hrem v u).
move=> e he.
have he2 : 0 < e / 2 by rewrite divr_gt0 // ltr0n.
have [rho [hrho hdomain]] := norm_differential_interior hD.
have [d [hd herror]] := norm_differential_remainder hD he2.
pose r := Num.min rho d / 3.
have hmin : 0 < Num.min rho d by rewrite lt_min hrho hd.
have hr : 0 < r by rewrite /r divr_gt0 // ltr0n.
have hrr : 2 * r < rho.
  have hm : Num.min rho d <= rho by rewrite ge_min lexx.
  rewrite /r; lra.
have hrd : 2 * r < d.
  have hm : Num.min rho d <= d by rewrite ge_min lexx orbT.
  rewrite /r; lra.
pose D0 x := D (a + x).
pose F x := f (a + x) - f a.
pose A0 := [set x | A (a + x)].
have hDf x : N p x < 2 * r -> has_norm_differential (N p) (N q) A0 F x (D0 x).
  move=> hx.
  exact: (norm_differential_translate (f a)
    (hfD _ (hdomain x (lt_trans hx hrr)))).
have hD00 : D0 0 = D a by rewrite /D0 addr0.
have hDr x : N p x < 2 * r -> forall w,
    N q ((D0 x - D0 0 - B x) w) <= (e / 2) * N p x * N p w.
  move=> hx w; rewrite hD00.
  have hh := herror x (hdomain x (lt_trans hx hrr)) (lt_trans hx hrd).
  have hb := hom_operator_norm_bound (@euclidean_inner_productP R p)
    (@euclidean_inner_productP R q) (@coordinate_basisP R p)
    (D (a + x) - D a - B x) w.
  apply: le_trans hb _.
  apply: ler_wpM2r; first exact: inner_norm_nonnegative.
  exact: hh.
have hB v : norm_bounded_linear (N p) (N q) (B v).
  exact: (@norm_finite_linear_bounded R (E p) (E q) (N p) (N q) (hN p) (hN q)
    p (@coordinate_basis R p) (@coordinate_basisP R p) (B v)).
exists r; split=> // u v hu hv.
have hh := @norm_second_difference_estimate R (E p) (E q) (N p) (N q)
  (hN p) (hN q) A0 F D0 B (e / 2) r (ltW he2) hr hDf hDr hB u v hu hv.
rewrite /F norm_second_difference_translate in hh.
have heq : 2 * (e / 2) = e by lra.
by rewrite heq in hh.
Qed.

End Symmetry.

Section SecondFundamentalForm.
Variable R : realType.
Variables n m : nat.
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation RM d := (real_norm_metric_space (hN d)).
Local Notation hBn := (@euclidean_inner_productP R n).
Local Notation hbn := (@coordinate_basisP R n).
Local Notation Tan M x := (norm_tangent_cone (N n) M x).
Local Notation dot := (@euclidean_inner_product R n).
Local Notation ON := (@euclidean_operator_norm R m n).

(** Source for [is_second_fundamental_form]: Allard 2.5(1), p. 423:
    b is symmetric and bilinear on Tan(M, a) × Tan(M, a), takes values in
    Nor(M, a), and v • Dg(a)(w) = - b(v, w) • g(a) for g in X^perp(M) and
    v, w in Tan(M, a). Here Dg(a) is the differential L at a of any map G
    on an open set W with G = g on M intersect W; only L on Tan(M, a)
    enters, which is the differential of g relative to M (Federer 3.1.22,
    p. 236). Definition. *)
Definition is_second_fundamental_form (M : set (E n)) (a : E n)
    (b : E n -> E n -> E n) : Prop :=
  [/\ forall v w, Tan M a v -> Tan M a w -> b v w = b w v,
    forall c v v' w, Tan M a v -> Tan M a v' -> Tan M a w ->
      b (c *: v + v') w = c *: b v w + b v' w,
    forall v w u, Tan M a v -> Tan M a w -> Tan M a u -> dot u (b v w) = 0 &
    forall g (W : set (E n)) G L v w, is_submanifold_normal_field M g ->
      (forall x, M x -> W x -> g x = G x) ->
      has_norm_differential (N n) (N n) W G a L -> Tan M a v -> Tan M a w ->
      dot v (L w) = - dot (b v w) (g a)].

(** Source for [submanifold_field_local_differential]: Allard 2.5,
    p. 422: a smooth map g on M has at each point a of M a local extension
    G of class infinity, hence differentiable at a (Federer 3.1.11,
    p. 220). Supporting lemma. *)
Lemma submanifold_field_local_differential (M : set (E n)) (g : E n -> E n) a :
  is_submanifold_smooth_map M g -> M a ->
  exists (W : set (E n)) G L, (forall x, M x -> W x -> g x = G x) /\
    has_norm_differential (N n) (N n) W G a L.
Proof.
move=> hg ha; have [W [G [hWa [hG hgG]]]] := hg a ha.
have [DG hDG] := (norm_class_firstP (hN n) (hN n) W G).1 (hG 1%N).
exists W, G, (DG a); split=> //.
exact: (norm_class_one_differential hDG hWa).
Qed.

Section Existence.
Variables (M : set (E n)) (a : E n).
Hypothesis hM : @is_euclidean_smooth_submanifold R n m M.
Hypothesis ha : M a.

(** Source for [second_fundamental_form_exists]: Allard 2.5(1), p. 423;
    blueprint al:2.5(1), first paragraph of the proof. With a chart
    (W, Y, phi, psi) at a, the differential DD of [u ↦ D psi(u)] at
    phi(a) and T = pi_Tan(M,a), the map
    b(v, w) = (1 - T)(DD(D phi(a)(w))(D phi(a)(v))) has the required
    properties. *)
Theorem second_fundamental_form_exists :
  exists b, is_second_fundamental_form M a b.
Proof.
have [W [Y [phi [psi [hC _]]]]] := submanifold_chart_exists hM ha.
have hWa := submanifold_chart_mem hC.
pose u0 := phi a.
have hYu0 : Y u0 := submanifold_chart_forward_range hC hWa.
have hpsiu0 : psi u0 = a := submanifold_chart_base_inverse hC ha hWa.
have [Dpsi [hDpsiClass hDpsi]] := @smooth_euclidean_raw_differential R m n Y
  psi (submanifold_chart_psi_smooth hC).
have [DD hDD] := (norm_class_firstP (hN m)
  (@euclidean_operator_norm_is_norm R m n) Y Dpsi).1 (hDpsiClass 1%N).
have hDDu0 := norm_class_one_differential hDD hYu0.
have [Dphi hDphi] := (norm_class_firstP (hN n) (hN m) W phi).1
  (submanifold_chart_phi_smooth hC 1%N).
have hDphia := norm_class_one_differential hDphi hWa.
have [_ hTanInv _] := submanifold_chart_tangent hC ha hWa hDphia
  (hDpsi _ hYu0).
have [T [hTo hTi]] := submanifold_tangent_projector_exists hM ha.
pose b0 v w := DD u0 (Dphi a w) (Dphi a v).
pose b v w := b0 v w - T (b0 v w).
have hsym v w : b0 v w = b0 w v.
  exact: (derivative_field_symmetric hDpsi hDDu0).
have hnor v w u : Tan M a u -> dot u (b v w) = 0.
  move=> hu; have [z <-] := (hTi u).2 hu.
  have h0 := orthogonal_projector_perp_orthogonal hTo z (b0 v w).
  by rewrite orthogonal_projector_perpE in h0.
exists b; split.
- by move=> v w _ _; rewrite /b hsym.
- move=> c v v' w _ _ _; rewrite /b /b0 (hom_linear (Dphi a) c v v').
  rewrite (hom_linear (DD u0 (Dphi a w)) c) (hom_linear T c).
  by rewrite scalerBr opprD addrACA.
- by move=> v w u _ _ hu; exact: hnor.
move=> g W' G L v w hg hgG hGL hv hw.
have hW'a := norm_domain_interior_member (hN n)
  (norm_differential_interior hGL).
pose v' := Dphi a v; pose w' := Dphi a w.
rewrite -hpsiu0 in hGL.
have hcomp := norm_differential_chain (hN m) (hN n) (hN n) (hDpsi _ hYu0) hGL.
have hint := norm_differential_interior hcomp.
have hDD' := norm_differential_restrict
  (fun u (hu : Y u /\ W' (psi u)) => hu.1) hint hDDu0.
pose Bv (K : Hom (E m) (E n)) (y : E n) : R^o := dot (K v') y.
have hBv : bilinear Bv.
  split.
  - move=> y c K K'; rewrite /Bv.
    have -> : (c *: K + K') v' = c *: K v' + K' v' by exact: hom_addE.
    exact: ((euclidean_inner_bilinear R n).1 y c (K v') (K' v')).
  - move=> K c y y'.
    exact: ((euclidean_inner_bilinear R n).2 (K v') c y y').
have hBb K y : `|Bv K y| <= N m v' * (ON K * N n y).
  apply: le_trans (inner_cauchy hBn (K v') y) _.
  rewrite mulrA [N m v' * _]mulrC.
  apply: ler_wpM2r; first exact: inner_norm_nonnegative.
  exact: (hom_operator_norm_bound (@euclidean_inner_productP R m) hBn
    (@coordinate_basisP R m) K v').
have hF := @norm_differential_bilinear_product R (E m) (Hom (E m) (E n)) (E n)
  R^o (N m) ON (N n) (fun t : R^o => `|t|) (hN m)
  (@euclidean_operator_norm_is_norm R m n) (hN n)
  (scalar_absolute_value_norm R) Bv hBv (N m v')
  (fun u => Y u /\ W' (psi u)) Dpsi (fun u => G (psi u)) u0 (DD u0)
  (hom_comp L (Dpsi u0)) (inner_norm_nonnegative _ _) hBb hDD' hcomp.
have hzero u : Y u /\ W' (psi u) -> Bv (Dpsi u) (G (psi u)) = 0.
  move=> [hu hw'].
  have [hMx hWx] := submanifold_chart_backward_range hC hu.
  have hphix : phi (psi u) = u := submanifold_chart_cancel hC hu.
  have hYx : Y (phi (psi u)) by rewrite hphix.
  have [_ _ hTanx] := submanifold_chart_tangent hC hMx hWx
    (norm_class_one_differential hDphi hWx) (hDpsi _ hYx).
  rewrite hphix in hTanx.
  have hvx : Tan M (psi u) (Dpsi u v') by rewrite hTanx; exists v'.
  rewrite /Bv -(hgG _ hMx hw').
  exact: (hg.2 (psi u) (Dpsi u v') hMx hvx).
have h0 : has_norm_differential (N m) (fun t : R^o => `|t|)
    (fun u => Y u /\ W' (psi u)) (fun u => Bv (Dpsi u) (G (psi u))) u0 0.
  apply: (@norm_differential_domain_agreement R (E m) R^o (N m)
    (fun t : R^o => `|t|) (hN m) _ (fun _ => 0)).
  - by move=> u hu; rewrite hzero.
  - exact: (@norm_differential_constant R (E m) R^o (N m)
      (fun t : R^o => `|t|) (hN m) (scalar_absolute_value_norm R) _ u0 0 hint).
have heq := norm_differential_unique (hN m) (scalar_absolute_value_norm R)
  hF h0.
have hw0 := congr1 (fun K : Hom (E m) R^o => K w') heq.
rewrite hom_zeroE /= in hw0.
rewrite /Bv /v' /w' hpsiu0 (hTanInv v hv) (hTanInv w hw) in hw0.
rewrite (hgG a ha hW'a).
have hTb : dot (T (b0 v w)) (G a) = 0.
  rewrite -(hgG a ha hW'a); apply: (hg.2 a _ ha).
  by apply/hTi; exists (b0 v w).
have hbE : dot (b v w) (G a) = dot (b0 v w) (G a).
  rewrite /b; have hl := (euclidean_inner_bilinear R n).1 (G a) (-1)
    (T (b0 v w)) (b0 v w).
  rewrite scaleN1r [_ + b0 v w]addrC in hl.
  by rewrite hl hTb scaler0 add0r.
rewrite hbE; move: hw0; rewrite addrC=> /eqP; rewrite addr_eq0=> /eqP ->.
by [].
Qed.

End Existence.

(** Source for [dot_subl]: the inner product of R^n is linear in its
    first argument (Federer 1.7.1, p. 27). Supporting lemma. *)
Lemma dot_subl (x y z : E n) : dot (x - y) z = dot x z - dot y z.
Proof.
have h := (euclidean_inner_bilinear R n).1 z (-1) y x.
rewrite !scaleN1r in h.
by rewrite [x - y]addrC h addrC.
Qed.

(** Source for [dot_subr]: the inner product of R^n is linear in its
    second argument (Federer 1.7.1, p. 27). Supporting lemma. *)
Lemma dot_subr (x y z : E n) : dot z (x - y) = dot z x - dot z y.
Proof.
by rewrite !(inner_symmetric hBn z) dot_subl.
Qed.

(** Source for [dot_self_eq0]: x • x = 0 only for x = 0 (Federer 1.7.1,
    p. 27). Supporting lemma. *)
Lemma dot_self_eq0 (x : E n) : dot x x = 0 -> x = 0.
Proof. by move=> h; apply/eqP; rewrite -euclidean_inner_eq0 h. Qed.

Section Uniqueness.
Variables (M U : set (E n)) (a : E n).
Hypothesis hM : @is_euclidean_smooth_submanifold R n m M.
Hypothesis hU : @open (RM n) U.
Hypothesis hMU : is_proper_inclusion M U.
Hypothesis ha : M a.

(** Source for [submanifold_normal_field_value]: blueprint al:2.5(1),
    uniqueness paragraph of the proof: every nu in Nor(M, a) is the value
    at a of some g in X^perp(M). With a smooth cutoff zeta of compact
    support in U and zeta(a) = 1 (Federer 3.1.13, p. 225, and 4.1.1,
    p. 344), g = Nor(M, zeta nu) belongs to X^perp(M) by 2.5(c), and
    g(a) = nu - pi_Tan(M,a)(nu) = nu. *)
Lemma submanifold_normal_field_value (nu : E n) :
  (forall u, Tan M a u -> dot u nu = 0) ->
  exists g, is_submanifold_normal_field M g /\ g a = nu.
Proof.
move=> hnu.
have hUint x : U x -> norm_domain_interior (N n) U x.
  move=> hx; apply: (proj2 (@norm_domain_interior_neighbourhood R (E n) (N n)
    (hN n) U x)).
  exact: (open_nbhs_nbhs (conj hU hx)).
have hKU : [set a] `<=` U by move=> x ->; exact: hMU.1.
have hKc : @compact (RM n) [set a] by exact: compact_set1.
pose K := @Build_smooth_compact_set R (E n) (N n) (hN n) U [set a] hKU hKc.
have [chi hchi] := smooth_compact_cutoff_exists hbn K hUint.
have [O [_ [hKO hO1]]] := smooth_cutoff_neighbourhood_plateau hchi.
have hchia : chi a = 1 := hO1 a (hKO a erefl).
pose G0 x := chi x *: nu.
have hTint x : (fun _ : E n => True) x ->
    norm_domain_interior (N n) (fun _ => True) x.
  by move=> _; exists 1; split=> //; exact: ltr01.
have hG0 : norm_class_all_orders (hN n) (hN n) U G0.
  move=> k; apply: (norm_class_open_restriction (fun _ _ => I) hUint).
  exact: (@norm_class_scalar_product R (E n) (E n) (N n) (N n) (hN n) (hN n)
    (fun _ => True) chi (fun _ => nu) k (smooth_cutoff_class hchi k)
    (@norm_class_constant R (E n) (E n) (N n) (N n) (hN n) (hN n)
      (fun _ => True) nu k hTint)).
have hsupp : @compact (RM n) (first_variation_support U G0).
  have -> : first_variation_support U G0 =
      @real_function_support R (RM n) chi `&`
      closure [set y : RM n | G0 y <> 0].
    apply/seteqP; split=> x.
    - move=> [hx hcl]; split=> //.
      apply: (closureS _ hcl)=> y hy hc; apply: hy.
      by rewrite /G0 hc scale0r.
    - move=> [hs hcl]; split=> //.
      exact: (smooth_cutoff_support_in_domain hchi hs).
  exact: (compact_closedI (smooth_cutoff_compact hchi)
    (@closed_closure (RM n) _)).
have [h [hh hk]] := submanifold_tangent_part_exists G0 hM.
have [_ hg] := allard_2_5_c hM hU hMU hG0 hsupp hh hk.
exists (fun x => G0 x - h x); split=> //.
have [P [hPo hPi]] := submanifold_tangent_projector_exists hM ha.
rewrite (hh a P ha (conj hPo hPi)) /G0 hchia scale1r.
have hPnu : P nu = 0.
  apply: dot_self_eq0.
  rewrite (allard_2_3_1 hPo nu nu); apply: hnu.
  by apply/hPi; exists nu.
by rewrite hPnu subr0.
Qed.

(** Source for [second_fundamental_form_unique]: Allard 2.5(1), p. 423;
    blueprint al:2.5(1), uniqueness: two maps with the properties of
    [is_second_fundamental_form] agree on Tan(M, a) × Tan(M, a), because
    their difference d(v, w) lies in Nor(M, a) and
    d(v, w) • g(a) = 0 for every g in X^perp(M). *)
Theorem second_fundamental_form_unique b b' :
  is_second_fundamental_form M a b -> is_second_fundamental_form M a b' ->
  forall v w, Tan M a v -> Tan M a w -> b v w = b' v w.
Proof.
move=> [_ _ hbN hb] [_ _ hbN' hb'] v w hv hw.
pose d := b v w - b' v w.
have hd u : Tan M a u -> dot u d = 0.
  by move=> hu; rewrite /d dot_subr (hbN v w u hv hw hu)
    (hbN' v w u hv hw hu) subrr.
have [g [hg hga]] := submanifold_normal_field_value hd.
have [W [G [L [hgG hGL]]]] := submanifold_field_local_differential
  (submanifold_field_smooth hg.1) ha.
have e1 := hb g W G L v w hg hgG hGL hv hw.
have e2 := hb' g W G L v w hg hgG hGL hv hw.
rewrite hga in e1 e2.
have hdd : dot d d = 0.
  rewrite {1}/d dot_subl.
  by apply/eqP; rewrite subr_eq0; apply/eqP; apply: oppr_inj; rewrite -e1 -e2.
by apply/eqP; rewrite -subr_eq0; apply/eqP; exact: dot_self_eq0.
Qed.

(** Source for [allard_2_5_1_a]: Allard 2.5(1), p. 423; blueprint
    al:2.5(1)(a): there is a unique symmetric bilinear map b(M; a) of
    Tan(M, a) × Tan(M, a) into Nor(M, a) with
    v • Dg(a)(w) = - b(M; a)(v, w) • g(a) for g in X^perp(M) and
    v, w in Tan(M, a). *)
Theorem allard_2_5_1_a :
  (exists b, is_second_fundamental_form M a b) /\
  forall b b', is_second_fundamental_form M a b ->
    is_second_fundamental_form M a b' ->
    forall v w, Tan M a v -> Tan M a w -> b v w = b' v w.
Proof.
split; first exact: second_fundamental_form_exists.
exact: second_fundamental_form_unique.
Qed.

(** Source for [is_mean_curvature_vector]: Allard 2.5(2), (3), p. 423:
    h is in Nor(M, a) and (Dg(a) o pi_Tan(M,a)) • S = - g(a) • h for
    g in X^perp(M), with Dg(a) as in [is_second_fundamental_form] and •
    the inner product of Hom(R^n, R^n) of Allard 2.2. For S =
    pi_Tan(M,a) this is h(M; a), for (a, S) in G_k(M) it is h(M; a, S).
    Definition. *)
Definition is_mean_curvature_vector (S : Hom (E n) (E n)) (h : E n) : Prop :=
  (forall u, Tan M a u -> dot u h = 0) /\
  forall g (W : set (E n)) G L T, is_submanifold_normal_field M g ->
    (forall x, M x -> W x -> g x = G x) ->
    has_norm_differential (N n) (N n) W G a L ->
    is_submanifold_tangent_projector m M a T ->
    hom_inner hBn hBn hbn (hom_comp L T) S = - dot (g a) h.

(** Source for [span_member]: a member u_i of a family lies in its span
    (Federer 1.6.1, p. 23). Supporting lemma. *)
Lemma span_member k (u : 'I_k -> E n) i : in_finite_span u (u i).
Proof.
exists (fun l => (l == i)%:R).
rewrite (bigD1 i) //= eqxx scale1r big1 ?addr0 // => l hl.
by rewrite (negbTE hl) scale0r.
Qed.

Section Frames.
Variable k : nat.
Variable S : Hom (E n) (E n).
Hypothesis hS : is_orthogonal_projector hBn hbn k S.
Hypothesis hSM : forall y, (exists z, S z = y) -> Tan M a y.

(** Source for [mean_curvature_vector_frame]: Allard 2.5(3), p. 423;
    blueprint al:2.5(1), last paragraph of the proof: if b is the second
    fundamental form at a and u_1, ..., u_k is an orthonormal basis of
    im S, then sum_i b(u_i, u_i) has the properties of h(M; a, S), since
    (Dg(a) o pi_Tan(M,a)) • S = sum_i Dg(a)(u_i) • u_i. *)
Lemma mean_curvature_vector_frame b (u : 'I_k -> E n) :
  is_second_fundamental_form M a b -> orthonormal_family dot u ->
  S = frame_projector hBn u ->
  is_mean_curvature_vector S (\sum_i b (u i) (u i)).
Proof.
move=> [_ _ hbN hb] hu hSu.
have huT i : Tan M a (u i).
  apply: hSM; rewrite hSu.
  exact: (proj2 (frame_projector_image hBn (u i) hu) (span_member u i)).
split.
- move=> w hw; rewrite (inner_sumr hBn); apply: big1=> i _.
  exact: hbN (u i) (u i) w (huT i) (huT i) hw.
move=> g W G L T hg hgG hGL [hTo hTi].
rewrite hSu (frame_projector_hom_inner hBn hbn u (hom_comp L T)).
rewrite (inner_sumr hBn) -sumrN; apply: eq_bigr=> i _.
have hTu : T (u i) = u i.
  have [z hz] := (hTi (u i)).2 (huT i).
  by rewrite -hz (orthogonal_projector_idempotent hTo z).
rewrite hom_compE hTu (inner_symmetric hBn (L (u i))).
rewrite (hb g W G L (u i) (u i) hg hgG hGL (huT i) (huT i)).
by rewrite (inner_symmetric hBn (b (u i) (u i))).
Qed.

(** Source for [mean_curvature_vector_unique]: Allard 2.5(2), (3),
    p. 423: two vectors with the properties of h(M; a, S) are equal, by
    the argument of [second_fundamental_form_unique]. *)
Lemma mean_curvature_vector_unique h h' :
  is_mean_curvature_vector S h -> is_mean_curvature_vector S h' -> h = h'.
Proof.
move=> [hn hh] [hn' hh'].
pose d := h - h'.
have hd w : Tan M a w -> dot w d = 0.
  by move=> hw; rewrite /d dot_subr (hn w hw) (hn' w hw) subrr.
have [g [hg hga]] := submanifold_normal_field_value hd.
have [W [G [L [hgG hGL]]]] := submanifold_field_local_differential
  (submanifold_field_smooth hg.1) ha.
have [T hT] := submanifold_tangent_projector_exists hM ha.
have e1 := hh g W G L T hg hgG hGL hT.
have e2 := hh' g W G L T hg hgG hGL hT.
rewrite hga in e1 e2.
have hdd : dot d d = 0.
  rewrite {2}/d dot_subr.
  by apply/eqP; rewrite subr_eq0; apply/eqP; apply: oppr_inj; rewrite -e1 -e2.
by apply/eqP; rewrite -subr_eq0; apply/eqP; exact: dot_self_eq0.
Qed.

(** Source for [allard_2_5_1_c]: Allard 2.5(3), p. 423; blueprint
    al:2.5(1)(c) and rem:2.5: for (a, S) in G_k(M), here with
    0 <= k <= m, there is a unique h(M; a, S) in Nor(M, a) with
    (Dg(a) o pi_Tan(M,a)) • S = - g(a) • h(M; a, S) for g in X^perp(M),
    and h(M; a, S) = sum_i b(M; a)(u_i, u_i) for every orthonormal basis
    u_1, ..., u_k of im S. *)
Theorem allard_2_5_1_c :
  (exists h, is_mean_curvature_vector S h) /\
  (forall h h', is_mean_curvature_vector S h ->
    is_mean_curvature_vector S h' -> h = h') /\
  forall b (u : 'I_k -> E n), is_second_fundamental_form M a b ->
    orthonormal_family dot u -> S = frame_projector hBn u ->
    is_mean_curvature_vector S (\sum_i b (u i) (u i)).
Proof.
split.
  have [b hb] := second_fundamental_form_exists hM ha.
  have [u [hu hSu]] := (orthogonal_projector_frame hBn hbn k S).1 hS.
  by exists (\sum_i b (u i) (u i)); exact: mean_curvature_vector_frame.
split; first exact: mean_curvature_vector_unique.
exact: mean_curvature_vector_frame.
Qed.

End Frames.

(** Source for [allard_2_5_1_b]: Allard 2.5(2), p. 423; blueprint
    al:2.5(1)(b): with T = pi_Tan(M,a) there is a unique h(M; a) in
    Nor(M, a) with (Dg(a) o T) • T = - g(a) • h(M; a) for g in X^perp(M),
    and h(M; a) = sum_i b(M; a)(u_i, u_i) for every orthonormal basis
    u_1, ..., u_m of Tan(M, a). *)
Theorem allard_2_5_1_b T :
  is_submanifold_tangent_projector m M a T ->
  (exists h, is_mean_curvature_vector T h) /\
  (forall h h', is_mean_curvature_vector T h ->
    is_mean_curvature_vector T h' -> h = h') /\
  forall b (u : 'I_m -> E n), is_second_fundamental_form M a b ->
    orthonormal_family dot u -> T = frame_projector hBn u ->
    is_mean_curvature_vector T (\sum_i b (u i) (u i)).
Proof.
move=> [hTo hTi].
by apply: allard_2_5_1_c=> // y /hTi.
Qed.

End Uniqueness.
End SecondFundamentalForm.
