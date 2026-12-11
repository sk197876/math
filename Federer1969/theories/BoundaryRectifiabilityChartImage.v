(** Federer (1969), 4.2.15, p. 413, lines 1–17: the image of a
    restricted current under a chart and its Lipschitzian left
    inverse.  Let psi : R^m -> R^n and g : R^n -> R^m be Lipschitzian
    with psi (g x) = x for x in a set A, and let V be a normal
    current of degree m in R^n with rectifiable boundary (V = T_i =
    T restricted to B(a_i,r_i) on p. 413).  Then
    (psi o g)_# V = psi_# (g_# V) is rectifiable, by 4.1.14, p. 371,
    4.1.24, p. 380, and the top-degree case
    [top_degree_rectifiable] of 4.2.10 and 4.1.10.  Moreover, for
    every flat W with spt W in A,
    M[(psi o g)_# V - V] <= (L^m + 1) M(V - W)
    where L bounds Lip(psi o g); with W = T restricted to
    B(a_i,r_i) intersected with psi(K) this is the estimate
    M[(psi o g)_# T_i - T_i] <= (4^m + 1) ||T|| [B(a_i,r_i) ~ psi(K)]
    behind the last display on p. 413 (4.1.14, 4.1.15,
    pp. 370–373). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP LipschitzBasic
  SmoothCompactSet CurrentSpaces CurrentSupportGeometry CurrentBoundary
  CurrentMassSealed CurrentMassBasic CurrentMassFiniteAlgebra
  CurrentFiniteMassLinearBound
  FlatCurrentsUP FlatCurrentUnion NormalCurrentsUP IntegralCurrentClassesUP
  IntegralCurrentUnionInclusions
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzPushforwardBoundary CurrentFlatLipschitzComposition
  CurrentFlatLipschitzProofIndependence CurrentFlatIdentityPushforward
  CurrentFlatLipschitzSupportAgreement CurrentFlatLipschitzMassDifference
  RectifiableCurrentPushforward
  BoundaryRectifiabilityIsoperimetric BoundaryRectifiabilityRetraction
  BoundaryRectifiabilityTopDegree.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [metric_lipschitz_bound_compose]: Lip(g o f) <=
    Lip(g) Lip(f), Federer 2.2.7, p. 64, as used for
    Lip(psi_j o g) < 4 on p. 413. *)
Lemma metric_lipschitz_bound_compose (R : realType) (T U W : metricType R)
    (f : T -> U) (g : U -> W) (a b : R) :
  is_metric_lipschitz_bound setT f a -> is_metric_lipschitz_bound setT g b ->
  is_metric_lipschitz_bound setT (fun x => g (f x)) (b * a).
Proof.
move=> [ha hf] [hb hg]; split; first exact: mulr_ge0.
move=> x y _ _; apply: (le_trans (hg (f x) (f y) Logic.I Logic.I)).
by rewrite -mulrA; apply: ler_wpM2l => //; exact: hf.
Qed.

Section ChartImage.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variables n k : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R k.+1).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k.+1)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY :=
  (inner_norm_real_norm (@euclidean_inner_productP R k.+1)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation FullX := (fun _ : X => True).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullX :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation hFullY :=
  (fun (y : Y) (_ : True) => @norm_full_domain_interior R Y NY y).
Local Notation CX j := (@current_space R h2 n FullX hFullX j).
Local Notation CY j := (@current_space R h2 k.+1 FullY hFullY j).
Local Notation MX j := (@CurrentMass.value R h2 n j FullX hFullX).
Local Notation bdX j := (@current_boundary R h2 n j FullX hFullX).
Local Notation FlatX j := (@is_flat_current R h2 n j FullX hFullX).
Local Notation iX := (fun (x : X) (_ : True) => Logic.I).
Local Notation iY := (fun (y : Y) (_ : True) => Logic.I).

Variables (psi : Y -> X) (g : X -> Y).
Hypothesis hPsi : @is_metric_lipschitz R YT XT setT psi.
Hypothesis hG : @is_metric_lipschitz R XT YT setT g.

Let hPsiLocal : @is_locally_metric_lipschitz R YT XT FullY psi :=
  metric_lipschitz_is_local hPsi.
Let hGLocal : @is_locally_metric_lipschitz R XT YT FullX g :=
  metric_lipschitz_is_local hG.

(** Source for [chart_map]: the map psi_j o g of Federer 4.2.15,
    p. 413. *)
Definition chart_map (x : X) : X := psi (g x).

Lemma chart_map_local : @is_locally_metric_lipschitz R XT XT FullX chart_map.
Proof.
apply: metric_lipschitz_is_local.
have [a [ha hba]] := hG; have [b [hb hbb]] := hPsi.
apply: (@metric_lipschitz_of_bound R XT XT setT chart_map (b * a)).
exact: metric_lipschitz_bound_compose hba hbb.
Qed.

Local Notation PushF j := (@CurrentFlatLipschitzPushforward.value R h2 n n j
  FullX FullX hFullX hFullX chart_map iX chart_map_local).
Local Notation PushG j := (@CurrentFlatLipschitzPushforward.value R h2 n k.+1
  j FullX FullY hFullX hFullY g iX hGLocal).
Local Notation PushPsi j := (@CurrentFlatLipschitzPushforward.value R h2 k.+1
  n j FullY FullX hFullY hFullX psi iY hPsiLocal).

(** Source for [chart_pushforward_composition]:
    (psi o g)_# V = psi_# (g_# V), Federer 4.1.14, p. 371. *)
Lemma chart_pushforward_composition (V : CX k.+1) (hV : FlatX k.+1 V) :
  PushF k.+1 V hV = PushPsi k.+1 (PushG k.+1 V hV)
    (proj1 (@CurrentFlatLipschitzPushforward.laws R h2 n k.+1 k.+1 FullX
      FullY hFullX hFullY g iX hGLocal V hV)).
Proof.
rewrite -(@current_flat_lipschitz_pushforward_composition R h2 n k.+1 n
  k.+1 FullX FullY FullX hFullX hFullY hFullX g psi iX iY hGLocal hPsiLocal
  V hV).
exact: current_flat_lipschitz_pushforward_data_independent.
Qed.

(** Source for [chart_pushforward_rectifiable]: if V is normal of
    degree m in R^n, boundary V is rectifiable and the statement of
    4.2.10 holds in degree m - 1 in R^m, then (psi o g)_# V is
    rectifiable: "g_# T_i in I_m(R^m), (psi_j o g)_# T_i in
    I_m(R^n)", Federer 4.2.15, p. 413, lines 7–10. *)
Theorem chart_pushforward_rectifiable (V : CX k.+1) (hV : FlatX k.+1 V) :
  @is_normal_current R h2 n FullX hFullX k.+1 V ->
  @is_rectifiable_current R h2 n FullX hFullX k (bdX k V) ->
  @isoperimetric_4_2_10_statement R h2 k.+1 k ->
  @is_rectifiable_current R h2 n FullX hFullX k.+1 (PushF k.+1 V hV).
Proof.
move=> hNormal [K hK] hIso.
have hBFlat : FlatX k (bdX k V).
  exact: (rectifiable_current_is_flat_finite_mass (ex_intro _ K hK)).1.
pose hGLaws := @CurrentFlatLipschitzPushforward.laws R h2 n k.+1 k.+1 FullX
  FullY hFullX hFullY g iX hGLocal V hV.
have hVY := @current_flat_lipschitz_pushforward_normal R h2 n k.+1 k.+1
  FullX FullY hFullX hFullY g iX hGLocal V hV hNormal.
have hBY := @current_flat_lipschitz_pushforward_boundary R h2 n k.+1 k
  FullX FullY hFullX hFullY g iX hGLocal V hV hBFlat.
have hBRect := @rectifiable_current_lipschitz_pushforward R h2 n k.+1 k
  FullX FullY hFullX hFullY g iX hGLocal K (bdX k V) hBFlat hK.
have hYRect : @is_rectifiable_current R h2 k.+1 FullY hFullY k.+1
    (PushG k.+1 V hV).
  apply: top_degree_rectifiable => //.
  by rewrite hBY; eexists; exact: hBRect.
have [L hL] := hYRect.
rewrite chart_pushforward_composition.
have h := @rectifiable_current_lipschitz_pushforward R h2 k.+1 n k.+1
  FullY FullX hFullY hFullX psi iY hPsiLocal L _ (proj1 hGLaws) hL.
by exists (CurrentLipschitzCompactImage.current_lipschitz_compact_image
  hFullY iY hPsiLocal L).
Qed.

Variable L : R.
Hypothesis hL : @is_metric_lipschitz_bound R XT XT setT chart_map L.
Variable A : set X.
Hypothesis hA : forall x, A x -> chart_map x = x.

(** Source for [chart_pushforward_fixed]: if spt W lies in A, then
    (psi o g)_# W = W, because psi o g is the identity on A, Federer
    4.1.15, p. 372, as used on p. 413, line 12. *)
Lemma chart_pushforward_fixed (W : CX k.+1) (hW : FlatX k.+1 W) :
  @current_support R h2 n FullX hFullX k.+1 W `<=` A ->
  PushF k.+1 W hW = W.
Proof.
move=> hSupport.
rewrite (@current_flat_lipschitz_support_agreement R h2 n n k.+1 FullX FullX
  hFullX hFullX chart_map (fun x => x) iX iX chart_map_local
  (@identity_local_lipschitz R n) W hW).
  exact: current_flat_lipschitz_identity_pushforward.
by move=> x hx; apply: hA; exact: hSupport.
Qed.

(** Source for [chart_pushforward_mass_bound]: for flat V, W with
    spt W in A and M(V - W) finite,
    M[(psi o g)_# V - V] <= (L^m + 1) M(V - W), Federer 4.1.14,
    p. 370, and 4.1.15, p. 372, as used on p. 413, lines 12–17. *)
Theorem chart_pushforward_mass_bound (V W : CX k.+1) (hV : FlatX k.+1 V)
    (hW : FlatX k.+1 W) :
  @current_support R h2 n FullX hFullX k.+1 W `<=` A ->
  (MX k.+1 (V - W) < +oo)%E ->
  (MX k.+1 (PushF k.+1 V hV - V) <=
    ((L ^+ k.+1 + 1) * fine (MX k.+1 (V - W)))%:E)%E.
Proof.
move=> hSupport hFinite.
have hDiff := @current_flat_lipschitz_mass_difference_bound R h2 n n k.+1
  FullX FullX hFullX hFullX chart_map iX chart_map_local V W hV hW L hL
  hFinite.
rewrite (chart_pushforward_fixed hW hSupport) in hDiff.
have hM : MX k.+1 (V - W) = (fine (MX k.+1 (V - W)))%:E.
  by rewrite fineK // ge0_fin_numE ?current_mass_nonnegative.
rewrite hM -EFinM in hDiff.
have hWV : (MX k.+1 (W - V) <= (fine (MX k.+1 (V - W)))%:E)%E.
  have hVW : (MX k.+1 (V - W) <= (fine (MX k.+1 (V - W)))%:E)%E.
    by rewrite -hM.
  have h0 : (MX k.+1 0 <= 0%:E)%E by rewrite current_mass_zero.
  have h := @current_finite_mass_linear_bound R h2 n k.+1 FullX hFullX (-1)
    (V - W) 0 _ 0 hVW h0.
  by rewrite addr0 scaleN1r opprB normrN normr1 mul1r addr0 in h.
have hEq : PushF k.+1 V hV - V = 1 *: (PushF k.+1 V hV - W) + (W - V).
  by rewrite scale1r addrA subrK.
rewrite hEq.
have h := @current_finite_mass_linear_bound R h2 n k.+1 FullX hFullX 1
  (PushF k.+1 V hV - W) (W - V) _ _ hDiff hWV.
apply: (le_trans h); rewrite normr1 mul1r lee_fin.
by rewrite mulrDl mul1r.
Qed.
End ChartImage.
