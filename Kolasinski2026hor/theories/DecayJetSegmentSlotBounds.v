(** Kolasiński, Lemma 10.5, equation (jc:Bbounds).
    The derivatives of the integrand are bounded on a compact ball
    containing the gradient segment. Those bounds are independent
    of the comparison scale and the point on the segment. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates FieldCoordinateExpansion CoordinateProjection FiniteInnerChartUP SphereIntegralParametric
  ScalarInnerProduct InnerProductUP InnerNorm InnerMetric InnerConvex InnerBoundedness
  InnerNormInequalities HomInner HomSpaceTopology FiniteNormMetricCompactness NormConvexHullDiameter
  HilbertFormCompactness RealNormUP NormMetric NormRegularity NormDifferentialUP
  NormHigherDifferential ContinuousMultilinearSealed ContinuousMultilinearNorm
  PartialFunctionExtensionSealed RegularityJetBounds NormCompactFunctionBound
  RegularityLinearCalculus RegularityStatement HoOrderBound SymmetricForms EllipticSystemForms Hom Bilinear
  RealPower.
From MK2 Require Import DecayMeanComparisonStationaryFamily DecayJetHessianSlotBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetSegmentSlotBounds.
Variables (R : realType) (k l : nat).
Local Notation m := (k.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R l).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation HP := (@euclidean_hom_inner_productP R m l).
Local Notation SP := (scalar_inner_productP R).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GH := (inner_norm_real_norm HP).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NX := (inner_norm IP).
Local Notation NH := (inner_norm HP).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation TH := (inner_metric_space HP).
Local Notation MH := (real_norm_metric_space GH).
Local Notation ZG p := (@ContinuousMultilinear.space R p H R^o NH NS GH GS).
Local Notation evG p := (@ContinuousMultilinear.evaluation R p H R^o NH NS GH GS).
Local Notation normG p := (@ContinuousMultilinear.norm R p H R^o NH NS GH GS).
Local Notation lawsG p := (@ContinuousMultilinear.laws R p H R^o NH NS GH GS).
Local Notation J G p := (@PartialFunctionExtension.value H (ZG p)
  (@norm_higher_differential R H R^o NH NS GH GS (fun j => ZG j) (fun j => evG j)
    (fun j => normG j) (fun j => lawsG j) setT G p) 0).
Variables (dG : H -> Hom H R^o) (Hess : H -> A).
Local Notation slot psi u v := (fun x : X => elliptic_form_value (Hess (psi x)) u v).

Theorem mk2_10_5_hessian_segment_uniform_bound (q : nat) (B : R) :
  0 <= B -> @mk2_9_23_comparison_integrand_differentials R k l dG Hess ->
  exists C, 0 <= C /\
  forall (U K : set X) (s delta : R) (psi : X -> H) (u v : H),
    0 < s -> K `<=` U -> (forall x, U x -> norm_domain_interior NX U x) ->
    NH u <= 1 -> NH v <= 1 ->
    ho_order_bound HP U K s delta q.+1 psi B ->
    ho_order_bound SP U K s delta q (slot psi u v) C.
Proof.
move=> B0 [G [D [smooth [actual [_ Hessian]]]]].
pose Z : set H := [set z | NH z <= B].
have compact_Z : compact [set z : MH | Z z].
  have compact_inner : compact (Z : set TH).
    pose HP' := @hom_inner_productP R X Y _ _
      (@euclidean_inner_productP R m) (@euclidean_inner_productP R l)
      m (@coordinate_basis R m) (@coordinate_basisP R m).
    have hp_eq : HP = HP' by apply: Prop_irrelevance.
    rewrite /Z hp_eq.
    apply: (@hom_space_boundedly_compact R X Y _ _
      (@euclidean_inner_productP R m) (@euclidean_inner_productP R l)
      m (@coordinate_basis R m) (@coordinate_basisP R m)
      l (@coordinate_basis R l) (@coordinate_basisP R l)).
    - exact: inner_norm_sublevel_closed.
    by exists B.
  have id_cont := @inner_to_given_norm_continuous R H _ HP NH GH 1 ler01
    (fun x => ltac:(by rewrite mul1r)).
  have id_Z : ((fun z : TH => (z : MH)) @` Z) = [set z : MH | Z z].
    by apply/seteqP; split=> z; [move=> [w Zw <-] | move=> Zz; exists z].
  rewrite -id_Z.
  exact: (continuous_compact (continuous_subspaceT id_cont) compact_inner).
have convex_Z : is_inner_convex Z.
  have eq_Z : Z = [set z : H | NH (z-0) <= B] by apply/seteqP; split=> z; rewrite /Z /= subr0.
  rewrite eq_Z; exact: (@norm_ball_inner_convex R H NH GH 0 B).
pose n := q.+3.
have [fields continuous_J] := @regularity_jet_bound_fields R H R^o NH NS GH GS setT G n (smooth n).
have choices j : exists c : R, 0 <= c /\ ((j <= n)%N -> forall z, Z z -> normG j (J G j z) <= c).
  case: (boolP (j <= n)%N)=> [jn|jn]; last by exists 0; split.
  have [c [c0 cap]] := @norm_class_zero_compact_bounded R H (ZG j) NH (normG j) GH
    (continuous_multilinear_norm_is_norm GS (lawsG j)) setT Z (J G j) compact_Z
    (fun _ _ => Logic.I) (continuous_J j jn).
  by exists c; split; [exact: ltW c0 | move=> _].
have [alpha bounds] := choice choices.
pose Smax := (1+B)*(\sum_(i < n.+1) alpha i).
have alpha0 p := (bounds p).1.
have sum0 : 0 <= \sum_(i < n.+1) alpha i by apply: sumr_ge0=> i _; exact: alpha0.
have S0 : 0 <= Smax by rewrite /Smax mulr_ge0 ?addr_ge0 ?ler01.
have term p : (p <= n)%N -> alpha p <= \sum_(i < n.+1) alpha i.
  move=> pn.
  have hp : (p < n.+1)%N by rewrite ltnS.
  pose j := @Ordinal n.+1 p hp.
  rewrite (bigD1 j) //= /j /= lerDl.
  by apply: sumr_ge0=> a _; exact: alpha0.
have formal_Hess z u v : setT z ->
    Hess z [tuple u; v] = evG 2%N [ffun i => tnth [tuple u; v] i] (J G 2%N z).
  move=> within; rewrite Hessian.
  by rewrite (@regularity_jet_bound_value R H R^o NH NS GH GS setT G 2%N z
    (D 2%N z) (actual 2%N z)).
have [E [L chart]] := @euclidean_hom_inner_chart_exists R m l.
pose N := (m * l)%N.
pose b (i : 'I_N) := E (@coordinate_basis R N i).
pose c (i : 'I_N) := regularity_inner_functional HP (b i).
have b_norm i : NH (b i) <= 1.
  by rewrite /b (finite_inner_chart_norm HP chart) coordinate_basis_inner_norm.
have c_bound i z : `|c i z| <= NH z.
  apply: le_trans (inner_cauchy HP z (b i)) _.
  by rewrite ler_piMr ?inner_norm_nonnegative.
have span z : z = \sum_(i < N) c i z *: b i.
  have coords i : c i z=L z i.
    change (euclidean_hom_inner_product z (E (@coordinate_basis R N i))=L z i).
    by rewrite -{1}(finite_inner_chart_right_inverse chart z) (finite_inner_chart_product chart) euclidean_inner_basis.
  transitivity (E (L z)); first exact: esym (finite_inner_chart_right_inverse chart z).
  rewrite -[L z]field_coordinate_expansion -(hom_as_linearE E) linear_sum.
  by apply: eq_bigr=> i _; rewrite linearZ coords.
pose C := N%:R*(N%:R*(Smax*(1+N%:R*2^+q*B)^+q)).
exists C; split.
- have N0 : 0 <= (N%:R:R) := ler0n R N.
  have factor0 : 0 <= 1+N%:R*2^+q*B :=
    addr_ge0 ler01 (mulr_ge0 (mulr_ge0 N0 (exprn_ge0 q (ler0n R 2))) B0).
  exact: (mulr_ge0 N0 (mulr_ge0 N0 (mulr_ge0 S0 (exprn_ge0 q factor0)))).
move=> U K s delta psi u v s0 in_U open_U u1 v1 order.
have smooth_psi : norm_class GX GH U psi 1.
  exact: (norm_class_lower (isT : (1 <= q.+1)%N) (ho_order_bound_class order)).
have [a [h [a0 [a_bound [holder cap]]]]] := ho_order_bound_size order.
have s_h : real_power s delta*h <= B.
  by apply: le_trans _ cap; rewrite lerDr.
have a_B : a <= B.
  by apply: le_trans _ cap; rewrite lerDl mulr_ge0 ?real_power_nonnegative ?holder.1.
have range x : K x -> Z (psi x).
  move=> Kx; exact: le_trans (a_bound x Kx) a_B.
have S_bound p : (p < n)%N -> alpha p+real_power s delta*(alpha p.+1*h) <= Smax.
  move=> pn.
  rewrite [real_power s delta*(_*h)]mulrCA /Smax mulrDl mul1r.
  apply: lerD; first exact: term (ltnW pn).
  rewrite [leRHS]mulrC.
  have next_le : alpha p.+1 <= \sum_(i < n.+1) alpha i := @term p.+1 pn.
  exact (ler_pM (alpha0 p.+1) (mulr_ge0 (real_power_nonnegative _ _) holder.1) next_le s_h).
exact: (@mk2_10_5_hessian_slot_order_bound R m H _ HP setT G Hess U K Z psi s delta
  N b c n q B h Smax alpha u v s0 in_U open_U span b_norm c_bound (smooth n)
  smooth_psi (fun _ _ => Logic.I) (fun _ _ => Logic.I) convex_Z range alpha0
  (fun p z pn Zz => (bounds p).2 pn z Zz) holder B0
  (fun i => ho_order_bound_partial i order) S_bound (ltac:(by rewrite addn2)) u1 v1 formal_Hess).
Qed.

End DecayJetSegmentSlotBounds.
