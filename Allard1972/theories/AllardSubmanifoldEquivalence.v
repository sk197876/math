(** Allard (1972), 2.5, printed p. 422; blueprint new:charts, last
    assertion, and rem:2.5:def: a set M of R^n is a smooth m dimensional
    submanifold in the sense of Federer 3.1.19, p. 231, if and only if it
    satisfies Allard's condition with global charts
    ([allard_federer_smooth_equiv]). The implication from Allard's
    condition is [allard_implies_federer_smooth]. For the converse, a
    graph chart of Federer 3.1.19(5) of class 1 is combined with a chart
    of class infinity: the inverse of p o psi is phi o g, hence of class
    infinity by Federer 3.1.11, p. 220 ([norm_class_inverse_from_first]),
    and g is of class infinity near p(a)
    ([smooth_submanifold_local_graph]). With a smooth cutoff chi near
    p(a), Allard's maps are psi' = p and
    phi' = j + chi (g - j) on the domain of g, phi' = j elsewhere
    ([federer_implies_allard_smooth]). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness FiniteCoordinates AdjointCriteria NormMetric
  NormDifferentialUP NormRegularity NormRegularityOperations
  NormRegularityLocal NormRegularityBilinear NormFiniteLinearBound
  NormBoundedLinearTopology NormOpenDomainLaws NormOpenPreimage
  CompactSupportFunctionUP SmoothCompactSet SmoothCompactCutoffUP
  SmoothCompactCutoffExistence FiniteInnerSmoothSubmanifoldUP
  SubmanifoldChartsUP SubmanifoldStraighteningCoordinates
  SubmanifoldCoordinateParametrisation SubmanifoldParametrisationGraph.
From Allard Require Import AllardSubmanifolds AllardSubmanifoldCharts.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Converse.
Variable R : realType.
Variables n m : nat.
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation RM d := (real_norm_metric_space (hN d)).

(** Source for [open_domain_interior]: an open set is an interior domain
    at each of its points (Federer 3.1.1, p. 209). Supporting lemma. *)
Lemma open_domain_interior d (O : set (E d)) x :
  @open (RM d) O -> O x -> norm_domain_interior (N d) O x.
Proof.
move=> hO hx; apply: (proj2 (@norm_domain_interior_neighbourhood R (E d) (N d)
  (hN d) O x)).
exact: (open_nbhs_nbhs (conj hO hx)).
Qed.

(** Source for [linear_norm_class]: a linear map of R^p into R^q is of
    class infinity on every open set (Federer 3.1.11, p. 220). Supporting
    lemma. *)
Lemma linear_norm_class p q (O : set (E p)) (L : {linear E p -> E q}) :
  @open (RM p) O ->
  norm_class_all_orders (hN p) (hN q) O (fun x => L x).
Proof.
move=> hO k.
exact: (@norm_class_linear R (E p) (E q) (N p) (N q) (hN p) (hN q) O
  (hom_of_linear L) k (fun x hx => open_domain_interior hO hx)
  (@norm_finite_linear_bounded R (E p) (E q) (N p) (N q) (hN p) (hN q) p
    (@coordinate_basis R p) (@coordinate_basisP R p) (hom_of_linear L))).
Qed.

(** Source for [smooth_submanifold_local_graph]: Federer 3.1.19(5),
    p. 231, with a graph map of class infinity: near each point b of a
    smooth m dimensional submanifold M there are an open set V0 containing
    p(b), an open set W0 containing b, an orthogonal projection p of R^n
    onto R^m with p o j = 1, and a map g of class infinity on V0 such that
    p(g(y)) = y and g(y) is in M for y in V0, and g(p(x)) = x for x in
    M intersect W0. *)
Theorem smooth_submanifold_local_graph (M : set (E n)) b :
  @is_euclidean_smooth_submanifold R n m M -> M b ->
  exists (V0 : set (E m)) (W0 : set (E n)) (p : {linear E n -> E m})
    (j : {linear E m -> E n}) (g : E m -> E n),
  [/\ (@open (RM m) V0 /\ V0 (p b)) /\ (@open (RM n) W0 /\ W0 b),
    norm_class_all_orders (hN m) (hN n) V0 g,
    (forall y, V0 y -> p (g y) = y /\ M (g y)),
    (forall x, M x -> W0 x -> V0 (p x) /\ g (p x) = x) &
    forall y, p (j y) = y].
Proof.
move=> hM hb.
have hM1 := euclidean_smooth_submanifold_class hM 1%N.
have hch : @has_orthogonal_graph_charts R n m 1 M.
  apply: (@open_parametrisations_orthogonal_graphs R n m 1 M (leqnn 1)).
  apply: (@convex_coordinates_open_parametrisations R n m 1 M (leqnn 1)).
  exact: (@submanifold_convex_coordinates R n m 1 M hM1).
have [T [p [j [g [hTb [hj [hadj [_ [_ [_ [hg1 [hgMT [hpg [hgp _]]]]]]]]]]]]]] :=
  hch b hb.
have [W [Y [phi [psi [hC _]]]]] := submanifold_chart_exists hM hb.
pose V := p @` T.
have hVopen : @open (RM m) V := norm_class_domain_open hg1.
have [rho [hrho hball]] := hTb.
pose O := [set x : E n | N n (x - b) < rho].
have hOopen : @open (RM n) O.
  rewrite openE=> x hx; apply: (proj1 (@norm_domain_interior_neighbourhood R
    (E n) (N n) (hN n) O x)).
  exact: (@norm_open_ball_domain_interior R (E n) (N n) (hN n) b rho x hx).
have hOT x : O x -> T x.
  by move=> hx; have := hball (x - b) hx; rewrite addrC subrK.
have hOb : O b.
  by rewrite /O /= subrr (inner_norm0 (@euclidean_inner_productP R n)).
have hWopen := submanifold_chart_open_domain hC.
have hYopen := submanifold_chart_open_parameters hC.
have hWb := submanifold_chart_mem hC.
have hg0 := norm_class_continuous hg1.
pose B := [set y | V y /\ (O `&` W) (g y)].
have hBopen : @open (RM m) B := norm_class_zero_open_preimage hg0
  (openI hOopen hWopen).
have hp := linear_norm_class p (@openT (RM n)).
have hpB : @open (RM n) [set x | setT x /\ B (p x)].
  exact: (norm_class_zero_open_preimage (norm_class_continuous (hp 0%N))
    hBopen).
pose Q := O `&` [set x | setT x /\ B (p x)].
have hQopen : @open (RM n) Q := openI hOopen hpB.
pose A := [set u | Y u /\ Q (psi u)].
have hAopen : @open (RM m) A := norm_class_zero_open_preimage
  (norm_class_continuous (submanifold_chart_psi_smooth hC 0%N)) hQopen.
pose F u := p (psi u).
pose sigma y := phi (g y).
have hTp y : V y -> T (g y) := fun hy => (hgMT y hy).2.
have hsigmaY y : B y -> Y (sigma y).
  move=> [_ [_ hw]]; rewrite /sigma.
  exact: (submanifold_chart_forward_range hC hw).
have hpsisigma y : B y -> psi (sigma y) = g y.
  move=> [hy [_ hw]]; rewrite /sigma.
  exact: (submanifold_chart_base_inverse hC (hgMT y hy).1 hw).
have hAB u : A u -> B (F u) by move=> [_ [_ [_ h]]].
have hBA y : B y -> A (sigma y).
  move=> hy; split; first exact: hsigmaY.
  rewrite hpsisigma //; have [hV [hO _]] := hy.
  by split=> //; split=> //; rewrite (hpg y hV).
have hsF u : A u -> sigma (F u) = u.
  move=> [hu [hO _]].
  have [hMx _] := submanifold_chart_backward_range hC hu.
  rewrite /sigma /F (hgp (psi u) (conj hMx (hOT _ hO))).
  exact: (submanifold_chart_cancel hC hu).
have hFs y : B y -> F (sigma y) = y.
  by move=> hy; rewrite /F hpsisigma // (hpg y hy.1).
have hFk k : norm_class (hN m) (hN m) A F k.
  have hFY := norm_class_compose_on (fun u _ => I)
    (submanifold_chart_psi_smooth hC k) (hp k).
  exact: (norm_class_open_restriction (fun u (hu : A u) => hu.1)
    (fun u hu => open_domain_interior hAopen hu) hFY).
have hg1B := norm_class_open_restriction (fun y (hy : B y) => hy.1)
  (fun y hy => open_domain_interior hBopen hy) hg1.
have hsigma1 : norm_class (hN m) (hN m) B sigma 1%N.
  exact: (norm_class_compose_on (fun y (hy : B y) => hy.2.2) hg1B
    (submanifold_chart_phi_smooth hC 1%N)).
have hsigma k := norm_class_inverse_from_first hAB hBA hsF hFs (hFk k) hsigma1.
have hBpb : B (p b).
  split; first by exists b=> //; exact: hOT.
  by rewrite (hgp b (conj hb (hOT b hOb))); split.
exists B, (Q `&` W), p, j, g; split.
- split; split; [exact: hBopen|exact: hBpb|exact: openI hQopen hWopen|].
  by split=> //; split.
- move=> k.
  have hc := norm_class_compose_on (fun y (hy : B y) => (hBA y hy).1)
    (hsigma k) (submanifold_chart_psi_smooth hC k).
  exact: (norm_class_domain_agreement (fun y hy => hpsisigma y hy) hc).
- by move=> y hy; split; [exact: hpg y hy.1|exact: (hgMT y hy.1).1].
- move=> x hx [[hO [_ hB]] _]; split=> //.
  exact: hgp x (conj hx (hOT x hO)).
- by move=> y; exact: ((orthogonal_iff_adjoint_left_inverse
    (@euclidean_inner_productP R m) hadj).1 hj y).
Qed.

(** Source for [federer_implies_allard_smooth]: blueprint new:charts,
    last assertion, converse part: a smooth m dimensional submanifold in
    the sense of Federer 3.1.19, p. 231, satisfies Allard's condition of
    2.5, p. 422 (blueprint rem:2.5:def). The global maps are psi' = p and
    phi'(y) = j(y) + chi(y) (g(y) - j(y)) for y in V0, phi'(y) = j(y)
    otherwise, with a smooth cutoff chi of compact support in V0 equal to
    one near p(a). *)
Theorem federer_implies_allard_smooth (M : set (E n)) :
  @is_euclidean_smooth_submanifold R n m M ->
  @is_allard_smooth_submanifold R n m M.
Proof.
move=> hM a ha.
have [V0 [W0 [p [j [g [[[hV0 hV0a] [hW0 hW0a]] hg hpg hgp hpj]]]]]] :=
  smooth_submanifold_local_graph hM ha.
pose c := p a.
have hKU : [set c] `<=` V0 by move=> y ->.
have hKc : @compact (RM m) [set c] by exact: compact_set1.
pose K := @Build_smooth_compact_set R (E m) (N m) (hN m) V0 [set c] hKU hKc.
have [chi hchi] := smooth_compact_cutoff_exists (@coordinate_basisP R m) K
  (fun y hy => open_domain_interior hV0 hy).
have [O [hO [hKO hO1]]] := smooth_cutoff_neighbourhood_plateau hchi.
have [r [hr hrO]] : exists r : R, 0 < r /\
    forall y, N m (y - c) < r -> O y.
  have [r [hr hb]] := proj2 (@norm_domain_interior_neighbourhood R (E m)
    (N m) (hN m) O c) (open_nbhs_nbhs (conj hO (hKO c erefl))).
  exists r; split=> // y hy.
  by have := hb (y - c) hy; rewrite addrC subrK.
have hsupp y : chi y != 0 -> V0 y.
  move=> /eqP hy; apply: (smooth_cutoff_support_in_domain hchi).
  exact: subset_closure.
have hOV0 y : O y -> V0 y.
  by move=> hy; apply: hsupp; rewrite (hO1 y hy) oner_neq0.
pose phi' y := if pselect (V0 y) is left _ then j y + chi y *: (g y - j y)
  else j y.
have hphiV y : V0 y -> phi' y = j y + chi y *: (g y - j y).
  by move=> hy; rewrite /phi'; case: pselect.
have hphiN y : chi y = 0 -> phi' y = j y.
  by move=> h0; rewrite /phi'; case: pselect=> _ //; rewrite h0 scale0r addr0.
have hcancel : cancel phi' (fun x => p x).
  move=> y; rewrite /phi'; case: pselect=> [hy|_]; last exact: hpj.
  rewrite linearD linearZ linearB /= hpj (hpg y hy).1.
  by rewrite subrr scaler0 addr0.
pose W := [set x | W0 x /\ N m (p x - c) < r].
have hp := linear_norm_class p (@openT (RM n)).
have hj := linear_norm_class j (@openT (RM m)).
exists W, (fun x => p x), phi'; split.
- have hball : @open (RM n) [set x | setT x /\
      [set y : E m | N m (y - c) < r] (p x)].
    have hballm : @open (RM m) [set y : E m | N m (y - c) < r].
      rewrite openE=> y hy; apply: (proj1 (@norm_domain_interior_neighbourhood
        R (E m) (N m) (hN m) _ y)).
      exact: (@norm_open_ball_domain_interior R (E m) (N m) (hN m) c r y hy).
    exact: (norm_class_zero_open_preimage (norm_class_continuous (hp 0%N))
      hballm).
  have -> : W = W0 `&` [set x | setT x /\
      [set y : E m | N m (y - c) < r] (p x)].
    apply/seteqP; split=> x [h1 h2]; first by split.
    by split=> //; case: h2.
  exact: openI hW0 hball.
- split=> //.
  by rewrite /c subrr (inner_norm0 (@euclidean_inner_productP R m)).
- exact: hp.
- move=> k; apply: norm_class_local=> y _.
  case: (pselect (V0 y))=> [hy|hy].
  + exists V0; split=> //; split=> //.
    apply: (norm_class_domain_agreement (fun z hz => esym (hphiV z hz))).
    apply: norm_class_add.
    * exact: norm_class_open_restriction (fun _ _ => I)
        (fun z hz => open_domain_interior hV0 hz) (hj k).
    * apply: (@norm_class_scalar_product R (E m) (E n) (N m) (N n) (hN m)
        (hN n) V0 chi (fun z => g z - j z) k).
      - exact: norm_class_open_restriction (fun _ _ => I)
          (fun z hz => open_domain_interior hV0 hz)
          (smooth_cutoff_class hchi k).
      - apply: norm_class_subtract; first exact: hg k.
        exact: norm_class_open_restriction (fun _ _ => I)
          (fun z hz => open_domain_interior hV0 hz) (hj k).
  + pose S := ~` @real_function_support R (RM m) chi.
    have hS : @open (RM m) S.
      by rewrite openC; exact: closed_closure.
    have hSy : S y.
      by move=> hs; apply: hy; exact: (smooth_cutoff_support_in_domain hchi hs).
    exists S; split=> //; split=> //.
    apply: (norm_class_domain_agreement (fun z hz =>
      esym (hphiN z (real_function_zero_off_support hz)))).
    exact: norm_class_open_restriction (fun _ _ => I)
      (fun z hz => open_domain_interior hS hz) (hj k).
- exact: hcancel.
- apply/seteqP; split=> x.
  + move=> [hx [hW0x hpx]]; split; last by split.
    have [hV hgx] := hgp x hx hW0x.
    exists (p x)=> //.
    by rewrite (hphiV _ hV) (hO1 _ (hrO _ hpx)) scale1r addrC subrK.
  + move=> [[y _ <-] [hW0x hpy]]; split; last by split.
    rewrite hcancel in hpy.
    have hOy := hrO y hpy; have hV := hOV0 y hOy.
    rewrite (hphiV y hV) (hO1 y hOy) scale1r addrC subrK.
    exact: (hpg y hV).2.
Qed.

(** Source for [allard_federer_smooth_equiv]: blueprint new:charts, last
    assertion: Allard's condition of 2.5, p. 422, holds if and only if M is
    a smooth m dimensional submanifold in the sense of Federer 3.1.19,
    p. 231. *)
Theorem allard_federer_smooth_equiv (M : set (E n)) :
  @is_allard_smooth_submanifold R n m M <->
  @is_euclidean_smooth_submanifold R n m M.
Proof.
split; first exact: allard_implies_federer_smooth.
exact: federer_implies_allard_smooth.
Qed.

End Converse.
