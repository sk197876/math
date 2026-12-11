(** Federer (1969), 4.2.28, p. 433: analytic chains.
    Printed definition.  "Assuming that W is an open subset of R^n we
    call T an m dimensional analytic chain in W if and only if
    T in F_m^loc(W) and (see 3.4.5, 3.4.8)
      dim var[ideal gamma_a(spt T)] <= m for a in spt T,
      dim var[ideal gamma_a(spt dT)] <= m - 1 for a in spt dT;
    in case m > 0 it follows that dT is an m - 1 dimensional analytic
    chain in W."
    Here F_m^loc(W) is the script F of 4.1.24, p. 381
    ([is_locally_integral_flat_current]).  For a set S and a point a,
    dim var[ideal gamma_a(S)] is the depth of the ideal of var[ideal
    gamma_a(S)] (3.4.8(3), p. 326), which equals the depth of ideal
    gamma_a(S) because ideal var(ideal gamma_a(S)) = ideal gamma_a(S)
    (3.4.5, p. 320).  The library states 3.4.8 for germs at 0; as in
    3.4.10 ([analytic_set_local_depth], AnalyticSetLocalDepth.v) the
    germ at a is transported to 0 by the translation x -> a + x.  Thus
    the formal condition reads [analytic_set_local_depth S a <= m].
    In degree 0 there is no boundary (Federer puts dT = 0 for T in
    D_0(W), 4.1.1, p. 344), and the second condition is void. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct TopologicalGroupUP FunctionalSupportUP
  CurrentSpaces CurrentBoundary CurrentBoundarySupport
  CurrentBoundarySquared CurrentSupportGeometry CurrentSupportNegate
  RectifiableCurrentWitnesses IntegralCurrentClassesUP
  IntegralCurrentLocalClasses AnalyticSetLocalDepth.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AnalyticChain.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Variable W : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Local Notation C m := (@current_space R h2 n W hW m).
Local Notation spt m T := (@current_support R h2 n W hW m T).
Local Notation bd m T := (@current_boundary R h2 n m W hW T).
Local Notation dimvar S a := (@analytic_set_local_depth R n S a).

(** Source for [analytic_chain_boundary_condition]: Federer 4.2.28,
    p. 433, "dim var[ideal gamma_a(spt dT)] <= m - 1 for a in spt dT",
    definition; void in degree 0, where dT = 0 (4.1.1, p. 344). *)
Definition analytic_chain_boundary_condition (m : nat) : C m -> Prop :=
  match m with
  | 0 => fun _ => True
  | j.+1 => fun T =>
      forall a, spt j (bd j T) a -> (dimvar (spt j (bd j T)) a <= j)%N
  end.

(** Source for [is_analytic_chain]: Federer 4.2.28, p. 433, "we call T
    an m dimensional analytic chain in W if and only if T in
    F_m^loc(W) and dim var[ideal gamma_a(spt T)] <= m for a in spt T,
    dim var[ideal gamma_a(spt dT)] <= m - 1 for a in spt dT",
    definition (dimension as in the header). *)
Definition is_analytic_chain (m : nat) (T : C m) : Prop :=
  [/\ @is_locally_integral_flat_current R h2 n W hW m T,
    forall a, spt m T a -> (dimvar (spt m T) a <= m)%N &
    analytic_chain_boundary_condition T].

(** Source for [analytic_chain_support_zero]: supporting lemma for
    Federer 4.2.28, p. 433: the zero current has empty support (4.1.1,
    p. 344). *)
Lemma analytic_chain_support_zero m (a : X) : ~ spt m (0 : C m) a.
Proof.
move=> [_ hNot]; apply: hNot.
exists setT; split=> //; split; first exact: openT.
move=> phi _.
by rewrite (linear0 (@current_value R h2 n W hW m)) hom_zeroE.
Qed.

(** Source for [analytic_chain_integral_flat_boundary]: supporting lemma
    for Federer 4.2.28, p. 433, "it follows that dT is an m - 1
    dimensional analytic chain": the boundary of a current in F_m(W)
    lies in F_(m-1)(W), since d(A + dS) = 0 + dA (4.1.24, p. 380). *)
Lemma analytic_chain_integral_flat_boundary j (T : C j.+1) :
  @is_integral_flat_current R h2 n W hW j.+1 T ->
  @is_integral_flat_current R h2 n W hW j (bd j T).
Proof.
move=> [K [A [S [hA [hS ->]]]]].
exists K, 0, A; split.
  exact: (@rectifiable_current_zero R h2 n j W hW K).
split; first exact: hA.
by rewrite linearD /= current_boundary_squared addr0 add0r.
Qed.

(** Source for [analytic_chain_locally_integral_flat_boundary]:
    supporting lemma for Federer 4.2.28, p. 433: the boundary of a
    current in F_m^loc(W) lies in F_(m-1)^loc(W) (4.1.24, p. 381), since
    spt d(T - S) c spt(T - S) (4.1.7, p. 356). *)
Lemma analytic_chain_locally_integral_flat_boundary j (T : C j.+1) :
  @is_locally_integral_flat_current R h2 n W hW j.+1 T ->
  @is_locally_integral_flat_current R h2 n W hW j (bd j T).
Proof.
move=> hT x hx; have [S [hS hxS]] := hT x hx.
exists (bd j S); split; first exact: analytic_chain_integral_flat_boundary.
move=> hBd; apply: hxS.
apply: (@current_boundary_support_subset R h2 n j W hW (T - S)).
by rewrite linearB.
Qed.

(** Source for [federer_4_2_28_boundary]: Federer 4.2.28, p. 433, "in
    case m > 0 it follows that dT is an m - 1 dimensional analytic chain
    in W".  The boundary condition of dT is void, as ddT = 0 has empty
    support. *)
Theorem federer_4_2_28_boundary j (T : C j.+1) :
  is_analytic_chain T -> is_analytic_chain (bd j T).
Proof.
move=> [hIF _ hBd]; split.
- exact: analytic_chain_locally_integral_flat_boundary.
- exact: hBd.
case: j T hIF hBd=> [|i] T _ _ //= a.
by rewrite current_boundary_squared=> /analytic_chain_support_zero.
Qed.

(** Source for [analytic_chain_zero]: supporting lemma for Federer
    4.2.28, p. 433, "The m dimensional analytic chains in W form a
    subgroup": the zero current is an analytic chain. *)
Lemma analytic_chain_zero m : is_analytic_chain (0 : C m).
Proof.
split.
- exact: (subgroup_unit
    (@locally_integral_flat_current_subgroup R h2 n m W hW)).
- by move=> a /analytic_chain_support_zero.
case: m=> [|j] //= a.
by rewrite linear0=> /analytic_chain_support_zero.
Qed.

(** Source for [analytic_chain_negate]: supporting lemma for Federer
    4.2.28, p. 433, "The m dimensional analytic chains in W form a
    subgroup": spt(-T) = spt T and spt d(-T) = spt dT (4.1.7, p. 356). *)
Lemma analytic_chain_negate m (T : C m) :
  is_analytic_chain T -> is_analytic_chain (- T).
Proof.
move=> [hIF hT hBd]; split.
- exact: (subgroup_inv
    (@locally_integral_flat_current_subgroup R h2 n m W hW)).
- by rewrite current_support_negate.
case: m T hIF hT hBd=> [|j] T _ _ //=.
by rewrite linearN /= current_support_negate.
Qed.
End AnalyticChain.
