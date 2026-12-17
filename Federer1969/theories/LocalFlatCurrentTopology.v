(** Federer (1969), 4.3.16, pp. 455–456. The original
    neighbourhoods define the topology of the abelian group of
    locally integral flat currents in an arbitrary open domain. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentBoundary IntegralCurrentClassesUP IntegralCurrentLocalClasses
  AnalyticChainUP TopologicalGroupUP
  LocalFlatCurrentNeighbourhood.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LocalFlatCurrentTopology.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation C := (@current_space R h2 n U hU m).
Local Notation Loc := (@is_locally_integral_flat_current R h2 n U hU m).
Local Notation Near := (@local_flat_current_near R h2 n m U hU).

(** Source for [local_flat_current_group]: the members of
    script-F_m^loc(U), Federer 4.1.24, p. 381, with the topology of
    4.3.16, pp. 455–456. *)
Record local_flat_current_group : Type := LocalFlatCurrent {
  local_flat_current_value : C;
  local_flat_current_class : Loc local_flat_current_value
}.
Local Notation G := local_flat_current_group.
Local Notation value := local_flat_current_value.

(** Source for [local_flat_current_group_ext]: equality of the
    actual locally integral-flat currents of Federer 4.3.16, p. 455. *)
Lemma local_flat_current_group_ext (S T : G) : value S = value T -> S = T.
Proof.
case: S=> S hS; case: T=> T hT /= e; subst T.
by rewrite (Prop_irrelevance hS hT).
Qed.

Local Lemma local_flat_current_zero : Loc (0 : C).
Proof.
exact: (subgroup_unit (@locally_integral_flat_current_subgroup R h2 n m U hU)).
Qed.

(** Source for [local_flat_group_zero]: the identity in
    Federer 4.3.16, p. 455. *)
Definition local_flat_group_zero : G := @LocalFlatCurrent 0 local_flat_current_zero.

(** Source for [local_flat_group_add]: the addition of locally
    flat currents in Federer 4.3.16, pp. 455–456. *)
Definition local_flat_group_add (S T : G) : G.
Proof.
exists (value S + value T).
exact: (subgroup_mul (@locally_integral_flat_current_subgroup R h2 n m U hU)
  (local_flat_current_class S) (local_flat_current_class T)).
Defined.

(** Source for [local_flat_group_negate]: inversion in the group
    of Federer 4.3.16, pp. 455–456. *)
Definition local_flat_group_negate (S : G) : G.
Proof.
exists (-value S).
exact: (subgroup_inv (@locally_integral_flat_current_subgroup R h2 n m U hU)
  (local_flat_current_class S)).
Defined.

(** Source for [local_flat_neighbourhood_index]: the indices
    (W,delta) of the neighbourhoods of Federer 4.3.16,
    pp. 455–456. *)
Definition local_flat_neighbourhood_index (p : set XT * R) : Prop :=
  open p.1 /\ compact (closure p.1) /\ closure p.1 `<=` U /\ 0 < p.2.
Local Notation I := local_flat_neighbourhood_index.

(** Source for [local_flat_current_nbhs]: translates of the
    original zero neighbourhoods of Federer 4.3.16, pp. 455–456. *)
Definition local_flat_current_nbhs (T : G) : set_system G :=
  filter_from I (fun i => [set S : G | Near i.1 i.2 (value S - value T)]).

Local Lemma local_flat_current_nbhs_proper T : ProperFilter (local_flat_current_nbhs T).
Proof.
apply: filter_from_proper.
- apply: filter_from_filter.
  + exists (set0, 1); rewrite /I /= closure0.
    by split; first exact: open0; split; [exact: compact0|split; [exact: sub0set|exact: ltr01]].
  + move=> [W d] [V e] [hW [hWC [hWU hd]]] [hV [hVC [hVU he]]].
    exists (W `|` V, Num.min d e).
    * rewrite /I /= closureU.
      split; first exact: openU hW hV.
      split; first exact: compactU hWC hVC.
      split; last by rewrite lt_min hd he.
      by move=> x [hx|hx]; [exact: hWU x hx|exact: hVU x hx].
    * move=> S hS; split.
      -- apply: local_flat_current_near_mono _ _ hS.
           by move=> x hx; left.
         by rewrite ge_min lexx.
      -- apply: local_flat_current_near_mono _ _ hS.
           by move=> x hx; right.
         by rewrite ge_min lexx orbT.
- move=> [W d] [_ [_ [_ hd]]].
  exists T; rewrite /= subrr.
  exact: local_flat_current_near_zero hd.
Qed.

Local Lemma local_flat_current_nbhs_singleton T A :
  local_flat_current_nbhs T A -> A T.
Proof.
move=> [[W d] [_ [_ [_ hd]]] hA]; apply: hA.
change (Near W d (value T - value T)).
by rewrite subrr; exact: local_flat_current_near_zero hd.
Qed.

Local Lemma local_flat_current_nbhs_nbhs T A :
  local_flat_current_nbhs T A -> local_flat_current_nbhs T (local_flat_current_nbhs^~ A).
Proof.
move=> [[W d] [hW [hC [hU' hd]]] hA].
exists (W,d); first by split.
move=> S hS.
have [e [he hST]] := local_flat_current_near_room hS.
exists (W,e); first by split.
move=> P hPS; apply: hA.
have h := local_flat_current_near_add hPS hST.
change (Near W (e + (d-e)) ((value P - value S) + (value S - value T))) in h.
by rewrite [e + _]addrC subrK -addrA [(-value S + _)]addrA addNr add0r in h.
Qed.

HB.instance Definition _ := gen_eqMixin G.
HB.instance Definition _ := gen_choiceMixin G.
HB.instance Definition _ := hasNbhs.Build G local_flat_current_nbhs.
HB.instance Definition _ := Nbhs_isNbhsTopological.Build G
  local_flat_current_nbhs_proper local_flat_current_nbhs_singleton
  local_flat_current_nbhs_nbhs.

(** Source for [federer_4_3_16_topological_group]: the original
    local flat topology in Federer 4.3.16, pp. 455–456.
    Addition uses half the given mass threshold at each factor. *)
Theorem federer_4_3_16_topological_group :
  @is_topological_group G local_flat_group_add local_flat_group_negate local_flat_group_zero.
Proof.
constructor.
- constructor.
  + by move=> P S T; apply: local_flat_current_group_ext; exact: addrA.
  + by move=> T; apply: local_flat_current_group_ext; exact: add0r.
  + by move=> T; apply: local_flat_current_group_ext; exact: addNr.
- move=> [S T] A [[W d] [hW [hC [hU' hd]]] hA].
  pose B P := [set Q : G | Near W (d/2) (value Q - value P)].
  have hd2 : 0 < d/2 by rewrite divr_gt0 ?ltr0n.
  have hB P : local_flat_current_nbhs P (B P).
    exists (W,d/2); first by repeat split.
    exact: subset_refl.
  exists (B S,B T); first by split; exact: hB.
  move=> [P Q] [hP hQ]; apply: hA.
  have h := local_flat_current_near_add hP hQ.
  change (Near W (d/2+d/2) ((value P-value S)+(value Q-value T))) in h.
  rewrite -splitr -addrACA -opprD in h.
  exact: h.
- move=> T A [[W d] hWd hA].
  exists (W,d)=> // S hS; apply: hA.
  change (Near W d (value S - value T)) in hS.
  change (Near W d (- value S - - value T)).
  have -> : - value S - - value T = -(value S-value T) by rewrite opprK opprB addrC.
  exact: local_flat_current_near_negate hS.
Qed.
End LocalFlatCurrentTopology.

(** Source for [federer_4_3_16_boundary_continuous]: continuity
    of the boundary on the local flat groups in Federer 4.3.16,
    p. 456. *)
Theorem federer_4_3_16_boundary_continuous
    (R : realType) (h2 : (1+1:R)!=0) n m
    (U : set (R_n R n)) (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x) :
  continuous (fun S : @local_flat_current_group R h2 n m.+1 U hU =>
    (@LocalFlatCurrent R h2 n m U hU
       (@current_boundary R h2 n m U hU (local_flat_current_value S))
       (analytic_chain_locally_integral_flat_boundary (local_flat_current_class S)))).
Proof.
move=> T A [[W d] hWd hA].
exists (W,d)=> // S hS; apply: hA.
change (@local_flat_current_near R h2 n m U hU W d
  (@current_boundary R h2 n m U hU (local_flat_current_value S) -
   @current_boundary R h2 n m U hU (local_flat_current_value T))).
rewrite -linearB.
exact: local_flat_current_near_boundary hS.
Qed.
