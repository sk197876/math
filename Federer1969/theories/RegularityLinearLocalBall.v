(** Federer (1969), 5.2.15, pp. 555 and 558: the inductive step of the
    proof, for a general linear system on an open set U. Suppose

      int <D theta (.) D g, A> = int D theta . Omega
        for theta in D[U, R^(n-m)],

    the forms A(x), x in U, are strongly elliptic, the coefficient
    maps y |-> <tau o sigma, A(y)> belong to the classes C^(0,delta) and
    C^(1,delta) of 5.2.15(7) on U, and Omega and g belong to
    C^(1,delta). If the assertion of 5.2.14, p. 552, holds, then near
    each point b of U the partial D_i g is of class 1 with a Hölder
    differential, and g belongs to C^(2,delta) on U.

    The proof chooses, as on p. 555, a ball U(b, rho) on which the
    Hölder constant of A is small compared with the ellipticity bound,
    and applies [regularity_linear_local_step]. The bounds of D_i A,
    D_i Omega and Dg on U(b, rho) come from their Hölder conditions on a
    fixed compact ball B(b, r0) in U. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom Bilinear TensorUP GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanRankOneInner InnerProductUP InnerNorm InnerNormInequalities
  InnerMetric HilbertFormCompactness ScalarInnerProduct RealNormUP NormMetric
  NormDifferentialUP NormDifferentialLocal NormClassOneUP NormRegularity
  NormBoundedLinearTopology
  NormRegularityOperations CoveringFamilyUP MetricClosedBalls SymmetricForms
  SymmetricOperatorNorm EllipticSymbolOperator EllipticSystemForms
  EllipticEnergyComparison EllipticInwardBalls ClassOneWeakHarmonic RealPower
  HolderConstant HolderConstantCalculus CurrentMapDifferential
  SubmanifoldCompactChartExistence FrozenSystemStatements
  ContinuousMultilinearSealed RegularityStatement RegularityJetPartials
  RegularityJetRecursion RegularityJetZero RegularityLinearCalculus
  RegularityLinearStep RegularitySetup RegularityQ2Tools RegularityQ2Local
  RegularityHolderStep RegularityEquationRestrict DifferenceQuotientBasics
  RegularityVectorWeakLimit RegularityHolderTwoLocal RegularityLinearLocal
  RegularityHomColumns RegularityLinearBallData.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularityHolderCenter.
Variables (R : realType) (m : nat) (W : lmodType R) (C : W -> W -> R).
Hypothesis hC : is_inner_product C.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NW := (inner_norm hC).
Local Notation T := (inner_metric_space hX).
Local Notation TW := (inner_metric_space hC).

(** Source for [regularity_holder_center_bound]: Federer 5.2.1,
    p. 532: a map with Hölder constant c on K is bounded on the points
    of K within distance rho of b by |f(b)| + c rho^delta. *)
Lemma regularity_holder_center_bound (K : set T) (f : X -> W)
    (delta c rho : R) (b x : X) :
  0 < delta -> is_holder_bound K (f : T -> TW) delta c -> K b -> K x ->
  NX (x - b) <= rho -> NW (f x) <= NW (f b) + c * real_power rho delta.
Proof.
move=> hd [hc hb] hbK hxK hxb.
have h := hb x b hxK hbK; rewrite !inner_metric_distanceE in h.
have -> : f x = (f x - f b) + f b by rewrite subrK.
apply: le_trans (inner_norm_triangle hC _ _) _.
rewrite [X in _ <= X]addrC lerD2r; apply: le_trans h _.
have hm := real_power_monotone (inner_norm_nonnegative hX (x - b)) hxb hd.
exact: ler_pM hc (real_power_nonnegative _ _) (lexx c) hm.
Qed.
End RegularityHolderCenter.

Section RegularityLinearLocalBall.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation hS := (scalar_inner_productP R).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GSi := (inner_norm_real_norm hS).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation TY := (inner_metric_space hY).
Local Notation TH := (inner_metric_space hH).
Local Notation TS := (inner_metric_space hS).
Local Notation D := (@current_map_differential R m k).
Local Notation Bo := (@metric_open_ball R T).
Local Notation Bc := (@metric_closed_ball R T).
Local Notation e := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation I := ('I_m * 'I_k)%type.
Local Notation E := (fun q : I => euclidean_rank_one_hom (e q.1) (ey q.2)).
Local Notation efv := (@elliptic_form_value R H).

(** Source for [regularity_linear_local_ball]: Federer 5.2.15, p. 555
    (the choice of U(b, rho)) and p. 558 (the inductive step), for a
    general linear system, assuming the assertion of 5.2.14, p. 552. *)
Theorem regularity_linear_local_ball (U : set X) (A : X -> S_m H R^o 2)
    (Om : X -> H) (g : X -> Y) (delta : R) :
  federer_5_2_14_holds R m k -> 0 < delta -> delta < 1 -> @open NT U ->
  (forall x, U x -> is_strongly_elliptic_form (A x)) ->
  (forall tau sigma : H, is_holder_jet_class hS U
    (fun y => (A y [tuple tau; sigma] : R^o)) 0 delta) ->
  (forall tau sigma : H, is_holder_jet_class hS U
    (fun y => (A y [tuple tau; sigma] : R^o)) 1 delta) ->
  is_holder_jet_class hH U Om 1 delta ->
  is_holder_jet_class hY U g 1 delta ->
  regularity_weak_equation U A Om g ->
  forall (i : 'I_m) (b : T), U b -> exists r beta : R,
    0 < r /\ Bo b r `<=` U /\
    norm_class GX GY (Bo b r) (fun x => D U g x (e i)) 1%N /\
    is_holder_bound (Bo b r)
      (D (Bo b r) (fun x => D U g x (e i)) : T -> TH) delta beta.
Proof.
move=> h5214 hd0 hd1 hUo hEll hA0 hA1 hOm hg hEq i b hb.
have hd1' : delta <= 1 := ltW hd1.
have hInt (s : R) y : Bo b s y -> norm_domain_interior NX (Bo b s) y.
  exact: elliptic_euclidean_ball_interior.
have hUint y : U y -> norm_domain_interior NX U y.
  move=> hy; apply: (norm_domain_interior_neighbourhood GX U y).2.
  exact: open_nbhs_nbhs (conj hUo hy).
pose a (r r' : I) (y : X) : R^o := A y [tuple E r; E r'].
have hA1c tau sigma : norm_class GX GSi U
    (fun y => (A y [tuple tau; sigma] : R^o)) 1.
  exact: (regularity_holder_jet_one_partial (hA1 tau sigma)).1.
have hOm1 : norm_class GX GH U Om 1 :=
  (regularity_holder_jet_one_partial hOm).1.
have hg1 : norm_class GX GY U g 1 := (regularity_holder_jet_one_partial hg).1.
(* the compact ball K0 = B(b, r0) in U *)
have [rho0 [hrho0 hU0]] := hUint b hb.
pose r0 := rho0 / 2.
have hr0 : 0 < r0 by rewrite divr_gt0.
pose K0 := Bc b r0.
have hK0c : compact (K0 : set T) :=
  @euclidean_inner_closed_ball_compact R m b r0.
have hK0U : K0 `<=` U.
  move=> z hz; have hzb := regularity_closed_ball_norm hz.
  have hlt : NX (z - b) < rho0.
    by apply: le_lt_trans hzb _; rewrite /r0; clear -hrho0; lra.
  by have := hU0 (z - b) hlt; rewrite addrC subrK.
have hK0b : K0 b by rewrite /K0 /metric_closed_ball /= mdistxx ltW.
have hBoK (s : R) : s <= r0 -> Bo b s `<=` K0.
  move=> hs z; rewrite /metric_open_ball /K0 /metric_closed_ball /= => hz.
  exact: le_trans (ltW hz) hs.
have hBcK (s : R) : s <= r0 -> Bc b s `<=` K0.
  move=> hs z; rewrite /K0 /metric_closed_ball /= => hz.
  exact: le_trans hz hs.
have hK0n x : K0 x -> NX (x - b) <= r0 :=
  @regularity_closed_ball_norm R m b r0 x.
pose rp0 := real_power r0 delta.
have hrp0 : 0 <= rp0 := real_power_nonnegative _ _.
(* the Hölder constants on K0 *)
pose ha0 (r r' : I) :=
  fine (holder_constant K0 (a r r' : T -> TS) delta).
have hA0b r r' : is_holder_bound K0 (a r r' : T -> TS) delta (ha0 r r').
  have hfin := regularity_holder_jet_zero_compact (hA0 (E r) (E r')) hK0c
    hK0U.
  exact: (holder_constant_finite_value hfin).1.
pose d (r r' : I) : X -> R^o := regularity_partial hS U (a r r') [:: i].
pose hd (r r' : I) := fine (holder_constant K0 (d r r' : T -> TS) delta).
have hdb r r' : is_holder_bound K0 (d r r' : T -> TS) delta (hd r r').
  apply: (holder_constant_finite_value _).1.
  exact: (regularity_holder_jet_one_partial (hA1 _ _)).2 i K0 hK0c hK0U.
pose dOm := regularity_partial hH U Om [:: i].
pose ho := fine (holder_constant K0 (dOm : T -> TH) delta).
have hob : is_holder_bound K0 (dOm : T -> TH) delta ho.
  apply: (holder_constant_finite_value _).1.
  exact: (regularity_holder_jet_one_partial hOm).2 i K0 hK0c hK0U.
pose dg (j : 'I_m) := regularity_partial hY U g [:: j].
pose hgj (j : 'I_m) := fine (holder_constant K0 (dg j : T -> TY) delta).
have hgb j : is_holder_bound K0 (dg j : T -> TY) delta (hgj j).
  apply: (holder_constant_finite_value _).1.
  exact: (regularity_holder_jet_one_partial hg).2 j K0 hK0c hK0U.
have hsc (t : R^o) : inner_norm hS t = `|t| := scalar_inner_normE t.
(* the constants *)
pose hA := \sum_(r : I) \sum_(r' : I) ha0 r r'.
pose a1 := \sum_(r : I) \sum_(r' : I) (`|d r r' b| + hd r r' * rp0).
pose a2 := \sum_(r : I) \sum_(r' : I) hd r r'.
pose o1 := NH (dOm b) + ho * rp0.
pose g0 := \sum_(j < m) (NY (dg j b) + hgj j * rp0).
pose g1 := \sum_(j < m) hgj j.
pose M0 := \sum_(r : I) \sum_(r' : I) `|a r r' b|.
have hA_0 : 0 <= hA.
  by apply: sumr_ge0=> r _; apply: sumr_ge0=> r' _; exact: (hA0b r r').1.
have ha10 : 0 <= a1.
  apply: sumr_ge0=> r _; apply: sumr_ge0=> r' _.
  exact: addr_ge0 (normr_ge0 _) (mulr_ge0 (hdb r r').1 hrp0).
have ha20 : 0 <= a2.
  by apply: sumr_ge0=> r _; apply: sumr_ge0=> r' _; exact: (hdb r r').1.
have ho10 : 0 <= o1.
  exact: addr_ge0 (inner_norm_nonnegative _ _) (mulr_ge0 hob.1 hrp0).
have hg00 : 0 <= g0.
  apply: sumr_ge0=> j _.
  exact: addr_ge0 (inner_norm_nonnegative _ _) (mulr_ge0 (hgb j).1 hrp0).
have hg10 : 0 <= g1 by apply: sumr_ge0=> j _; exact: (hgb j).1.
(* ellipticity at b and the constants of 5.2.14 *)
have hM0 : (symmetric_operator_norm GH.1 NS (A b) <= M0%:E)%E.
  exact: regularity_form_norm_coordinate.
have [c [M [c0 [hc [hcM [hcc0 [_ [_ hpert]]]]]]]] :=
  regularity_ellipticity_setup (hEll b hb) hM0.
have [hcb hMb] : is_strong_ellipticity_bound (A b) c /\
    (symmetric_operator_norm GH.1 NS (A b) <= M%:E)%E.
  have hcc : 0 <= c0 - c by rewrite subr_ge0; exact: ltW.
  apply: hpert; apply: (@regularity_form_distance R m k (A b) (A b))=> //.
  move=> s t; rewrite subrr normr0.
  by rewrite !mulr_ge0 // inner_norm_nonnegative.
have [eps [Gamma [heps h5214c]]] := h5214 c M delta hc hcM hd0 hd1.
(* the radius rho *)
pose mc := Num.min (c / 2) eps.
have hmc : 0 < mc by rewrite lt_min heps andbT divr_gt0.
pose kap := mc / (hA + 1).
have hA1p : 0 < hA + 1 by rewrite ltr_wpDl.
have hkap : 0 < kap by rewrite divr_gt0.
have [rho1 [hrho1 hrho1d]] := regularity_small_radius hd0 hkap.
pose rho := Num.min r0 rho1.
have hrho : 0 < rho by rewrite lt_min hr0 hrho1.
have hrho_0 : rho <= r0 by rewrite ge_min lexx.
have hrho_1 : rho <= rho1 by rewrite ge_min lexx orbT.
pose r := rho / 4.
pose R0 := rho / 2.
pose R1 := rho / 2 + rho / 4.
have hr : 0 < r by rewrite divr_gt0.
have hrR0 : r < R0 by rewrite /r /R0; clear -hrho; lra.
have hR01 : R0 < R1 by rewrite /R0 /R1; clear -hrho; lra.
have hR1rho : R1 < rho by rewrite /R1; clear -hrho; lra.
have hR10 : 0 <= R1 by rewrite /R1; clear -hrho; lra.
have hBoU : Bo b rho `<=` U by move=> z hz; exact: hK0U (hBoK rho hrho_0 z hz).
have hBoK0 : Bo b rho `<=` K0 := hBoK rho hrho_0.
have hBcK0 : Bc b R1 `<=` K0.
  by apply: hBcK; apply: le_trans hrho_0; exact: ltW.
have hsmall : real_power R1 delta * hA <= mc.
  have h1 : real_power R1 delta <= kap.
    rewrite -hrho1d; apply: real_power_monotone hR10 _ hd0.
    exact: le_trans (ltW hR1rho) hrho_1.
  apply: le_trans (ler_wpM2r hA_0 h1) _.
  rewrite /kap mulrAC ler_pdivrMr // ler_pM2l // lerDl.
  exact: ler01.
have hsmall1 : real_power R1 delta * hA <= c / 2.
  by apply: le_trans hsmall _; rewrite ge_min lexx.
have hsmall2 : real_power R1 delta * hA <= eps.
  by apply: le_trans hsmall _; rewrite ge_min lexx orbT.
(* the coefficient field of A and the form D_i A *)
pose dA := regularity_linear_partial_form U A i.
have hdAE x (tau sigma : H) : U x ->
    efv (dA x) tau sigma =
      regularity_partial hS U (fun y => (A y [tuple tau; sigma] : R^o))
        [:: i] x.
  by move=> hx; exact: regularity_linear_partial_formE.
have hAfield (tau sigma : H) : exists L : X -> Hom X R^o,
    is_norm_class_one_field NX NS (Bo b rho)
      (fun y => (efv (A y) tau sigma : R^o)) L /\
    forall x, Bo b rho x -> L x (e i) = efv (dA x) tau sigma.
  have hcl : norm_class GX GS U
      (fun y => (A y [tuple tau; sigma] : R^o)) 1.
    exact/regularity_scalar_class.
  move/norm_class_firstP: hcl=> [L hL].
  exists L; split.
    exact: regularity_class_one_field_open_subset hL hBoU (@hInt rho).
  move=> x hx; have hxU := hBoU x hx.
  rewrite hdAE //; apply/esym/regularity_partial_first.
  apply/regularity_scalar_differential.
  exact: norm_class_one_differential hL _ hxU.
have hdAb x : Bo b rho x ->
    (symmetric_operator_norm GH.1 NS (dA x) <= a1%:E)%E.
  move=> hx; have hxK := hBoK0 x hx; have hxU := hBoU x hx.
  apply: le_trans (regularity_form_norm_coordinate _) _.
  rewrite lee_fin; apply: ler_sum=> r' _; apply: ler_sum=> r'' _.
  have -> : dA x [tuple E r'; E r''] = d r' r'' x.
    by have := hdAE x (E r') (E r'') hxU.
  have := regularity_holder_center_bound hd0 (hdb r' r'') hK0b hxK (hK0n x hxK).
  by rewrite !hsc.
have hdAH : elliptic_coefficient_holder_bound (Bo b rho) dA delta a2.
  split=> // x y hx hy.
  have hxK := hBoK0 x hx; have hyK := hBoK0 y hy.
  apply: le_trans (regularity_form_norm_coordinate _) _.
  rewrite lee_fin /a2 mulr_suml; apply: ler_sum=> r' _.
  rewrite mulr_suml; apply: ler_sum=> r'' _.
  have -> : (dA x - dA y) [tuple E r'; E r''] = d r' r'' x - d r' r'' y.
    have := elliptic_form_value_sub (dA x) (dA y) (E r') (E r'').
    rewrite /elliptic_form_value=> ->.
    have h1 := hdAE x (E r') (E r'') (hBoU x hx).
    have h2 := hdAE y (E r') (E r'') (hBoU y hy).
    rewrite /elliptic_form_value in h1 h2.
    by rewrite h1 h2.
  have := (hdb r' r'').2 x y hxK hyK.
  by rewrite !inner_metric_distanceE hsc.
(* the field of Omega *)
have hOmfield : exists L : X -> Hom X H,
    is_norm_class_one_field NX NH (Bo b rho) Om L /\
    forall x, Bo b rho x -> L x (e i) = dOm x.
  move/norm_class_firstP: hOm1=> [L hL].
  exists L; split.
    exact: regularity_class_one_field_open_subset hL hBoU (@hInt rho).
  move=> x hx; apply/esym/regularity_partial_first.
  exact: norm_class_one_differential hL _ (hBoU x hx).
have hdOmb x : Bo b rho x -> NH (dOm x) <= o1.
  move=> hx; have hxK := hBoK0 x hx.
  exact: regularity_holder_center_bound hd0 hob hK0b hxK (hK0n x hxK).
have hdOmH : is_holder_bound (Bo b rho) (dOm : T -> TH) delta ho.
  by split; [exact: hob.1|move=> x y hx hy; exact: hob.2 _ _ (hBoK0 x hx)
    (hBoK0 y hy)].
(* the data of g *)
have hgrho : norm_class GX GY (Bo b rho) g 1%N.
  exact: norm_class_one_open_subset hg1 hBoU (@hInt rho).
have hDg x : Bo b rho x -> D (Bo b rho) g x = D U g x.
  by move=> hx; exact: current_map_differential_open_subset hg1 hBoU
    (hInt rho x hx).
have hDgj j x : U x -> D U g x (e j) = dg j x.
  by move=> hx; rewrite /dg (regularity_partial_first_euclidean (k := 1)).
have hgb0 x : Bo b rho x -> NH (D (Bo b rho) g x) <= g0.
  move=> hx; have hxK := hBoK0 x hx; rewrite hDg //.
  apply: le_trans (regularity_hom_norm_columns _) _.
  apply: ler_sum=> j _; rewrite hDgj; last exact: hBoU.
  exact: regularity_holder_center_bound hd0 (hgb j) hK0b hxK (hK0n x hxK).
have hgH : is_holder_bound (Bo b rho) (D (Bo b rho) g : T -> TH) delta g1.
  split=> // x y hx hy.
  have hxK := hBoK0 x hx; have hyK := hBoK0 y hy.
  rewrite inner_metric_distanceE (hDg x hx) (hDg y hy).
  apply: le_trans (regularity_hom_norm_columns _) _.
  rewrite /g1 mulr_suml; apply: ler_sum=> j _.
  rewrite regularity_hom_subE hDgj; last exact: hBoU.
  rewrite hDgj; last exact: hBoU.
  by have := (hgb j).2 x y hxK hyK; rewrite !inner_metric_distanceE.
(* the Hölder condition of A on B(b, R1) *)
have hAH : elliptic_coefficient_holder_bound (Bc b R1) A delta hA.
  split=> // x y hx hy.
  have hxK := hBcK0 x hx; have hyK := hBcK0 y hy.
  apply: le_trans (regularity_form_norm_coordinate _) _.
  rewrite lee_fin /hA mulr_suml; apply: ler_sum=> r' _.
  rewrite mulr_suml; apply: ler_sum=> r'' _.
  have -> : (A x - A y) [tuple E r'; E r''] = a r' r'' x - a r' r'' y.
    have := elliptic_form_value_sub (A x) (A y) (E r') (E r'').
    by rewrite /elliptic_form_value=> ->.
  have := (hA0b r' r'').2 x y hxK hyK.
  by rewrite !inner_metric_distanceE hsc.
(* the equation on U(b, rho) *)
have hEqrho : regularity_weak_equation (Bo b rho) A Om g.
  exact: regularity_weak_equation_restrict hBoU (@hInt rho) hUint hg1 hEq.
have [hcl [hhol _]] := @regularity_linear_local_step R m k c M delta eps Gamma
  A dA Om dOm g i b r R0 R1 rho hA a1 a2 o1 ho g0 g1 h5214c hr hrR0 hR01
  hR1rho hc hcM hd0 hd1' hAfield ha10 hdAb hdAH hOmfield ho10 hdOmb hdOmH
  hgrho hg00 hgb0 hgH hcb hMb hAH hsmall1 hsmall2 hEqrho.
have hrsub : Bo b r `<=` Bo b rho.
  move=> z; rewrite /metric_open_ball /= => hz.
  by apply: lt_trans hz _; rewrite /r; clear -hrho; lra.
have hagree y : Bo b r y -> D (Bo b rho) g y (e i) = D U g y (e i).
  by move=> hy; rewrite hDg //; exact: hrsub.
exists r, (@regularity_step_bound R m c M Gamma delta r R0 R1 g0
  (o1 + a1 * g0) (ho + (a2 * g0 + a1 * g1))).
split=> //; split; first by move=> z hz; exact: hBoU (hrsub z hz).
split; first exact: norm_class_domain_agreement hagree hcl.
split; first exact: hhol.1.
move=> x y hx hy.
rewrite !(regularity_differential_agree_value hcl hagree) //.
exact: hhol.2.
Qed.

(** Source for [regularity_linear_local_jet]: Federer 5.2.15(7),
    p. 554, at the order 2 for a solution g of a general linear system:
    under the hypotheses of [regularity_linear_local_ball], g belongs to
    C^(2,delta) on U. *)
Corollary regularity_linear_local_jet (U : set X) (A : X -> S_m H R^o 2)
    (Om : X -> H) (g : X -> Y) (delta : R) :
  federer_5_2_14_holds R m k -> 0 < delta -> delta < 1 -> @open NT U ->
  (forall x, U x -> is_strongly_elliptic_form (A x)) ->
  (forall tau sigma : H, is_holder_jet_class hS U
    (fun y => (A y [tuple tau; sigma] : R^o)) 0 delta) ->
  (forall tau sigma : H, is_holder_jet_class hS U
    (fun y => (A y [tuple tau; sigma] : R^o)) 1 delta) ->
  is_holder_jet_class hH U Om 1 delta ->
  is_holder_jet_class hY U g 1 delta ->
  regularity_weak_equation U A Om g ->
  is_holder_jet_class hY U g 2 delta.
Proof.
move=> h5214 hd0 hd1 hUo hEll hA0 hA1 hOm hg hEq.
apply: (regularity_holder_jet_two_local hd0 hUo
  (regularity_holder_jet_one_partial hg).1).
exact: (regularity_linear_local_ball h5214 hd0 hd1 hUo hEll hA0 hA1 hOm hg
  hEq).
Qed.
End RegularityLinearLocalBall.
