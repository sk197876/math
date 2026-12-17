(** Federer (1969), 4.3.13, p. 451: extend fields and scalar
    weights on the target carrier by zero for ambient integration. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality functions reals topology subtype_topology.
From Federer Require Import TopologicalBorel BorelFamilyUP BorelFamilyBasic BorelFamilyRedundancy
  BorelFunctionUP BorelFunctionBasic IsotropyGroupTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope classical_set_scope.

Section SliceManifoldBorel.
Variables X Y : topologicalType.
Variable B : set X.
Local Notation BT := [the topologicalType of set_type B].
Variable u : BT -> Y.
Variable zero : Y.

(** Source for [slice_manifold_extend]: the original weight on B in
    Federer 4.3.13, p. 451, with its zero extension for the subset
    integral in 2.4.10, p. 85. *)
Definition slice_manifold_extend (x : X) : Y :=
  if pselect (B x) is left hx then u (exist _ x (mem_set hx)) else zero.

Lemma slice_manifold_extend_inside (b : BT) : slice_manifold_extend (set_val b) = u b.
Proof.
rewrite /slice_manifold_extend; case: pselect=> h.
- congr (u _); case: b h=> x hx h; congr (exist _ x _); exact: bool_irrelevance.
- exfalso; exact: h (set_valP b).
Qed.

Lemma slice_manifold_extend_outside x : ~ B x -> slice_manifold_extend x = zero.
Proof. by move=> hx; rewrite /slice_manifold_extend; case: pselect. Qed.

(** Source for [slice_manifold_relative_borel]: every relative
    Borel set is cut out by an ambient Borel set, by generation
    in Federer 2.2.1, pp. 59–60. This implements the relative
    Baire weight of 4.3.13, p. 451. *)
Local Lemma slice_manifold_relative_borel (E : set BT) : borel_set E ->
  exists F : set X, borel_set F /\ E = set_val @^-1` F.
Proof.
pose G : set (set BT) := [set A | exists F : set X, borel_set F /\ A = set_val @^-1` F].
apply: (@generated_borel_family_least BT setT (@open BT) _ (borel_sets_specification BT) G).
- apply: borel_family_of_union.
  + exists set0; split; first exact: open_borel_set open0.
    reflexivity.
  + by move=> A _ b _.
  + move=> A [F [hF ->]]; exists (~` F); split; first exact: borel_set_complement hF.
    by rewrite setTD.
  + move=> Q hQ hCount.
    have hChoose (A : set BT) : exists F : set X, Q A -> borel_set F /\ A = set_val @^-1` F.
      case: (pselect (Q A))=> hA.
      - have [F hF] := hQ A hA; by exists F.
      - by exists set0=> h; exfalso; exact: hA h.
    have [F hF] := choice hChoose.
    exists (\bigcup_(A in Q) F A); split.
    * exact: (borel_set_countable_union hCount (fun A hA => (hF A hA).1)).
    * apply/seteqP; split=> b [A hA hb]; exists A=> //.
      -- by rewrite (hF A hA).2 in hb.
      -- by rewrite (hF A hA).2.
- move=> A [F hF <-]; exists F; split=> //.
  exact: open_borel_set hF.
Qed.

(** Source for [slice_manifold_extend_borel]: measurability of the
    ambient zero-extended weight in Federer 4.3.13, p. 451, by the
    Borel inverse-image criterion 2.2.14, p. 70. *)
Theorem slice_manifold_extend_borel : borel_set B -> is_borel_function u ->
  is_borel_function slice_manifold_extend.
Proof.
move=> hB hu O hO.
have [F [hF hPre]] := slice_manifold_relative_borel (hu O hO).
have hOn x : B x -> (O (slice_manifold_extend x) <-> F x).
  move=> hx; pose b : BT := exist _ x (mem_set hx).
  change (O (slice_manifold_extend (set_val b)) <-> F x).
  rewrite slice_manifold_extend_inside.
  change ((u @^-1` O) b <-> F x).
  by rewrite hPre.
have hBF := borel_family_binary_intersection (borel_sets_family X) hB hF.
case: (pselect (O zero))=> hZero.
- have hEq : slice_manifold_extend @^-1` O = (B `&` F) `|` ~` B.
    apply/seteqP; split=> x.
    + move=> hx; case: (pselect (B x))=> hb; last by right.
      by left; split=> //; exact: (hOn x hb).1 hx.
    + move=> [[hb hf]|hb]; first exact: (hOn x hb).2 hf.
      change (O (slice_manifold_extend x)); by rewrite (@slice_manifold_extend_outside x hb).
  by rewrite hEq; exact: (borel_family_binary_union (borel_sets_family X) hBF (borel_set_complement hB)).
- have hEq : slice_manifold_extend @^-1` O = B `&` F.
    apply/seteqP; split=> x.
    + move=> hx; have hb : B x.
        apply/not_notP=> hNot; apply: hZero.
        change (O (slice_manifold_extend x)) in hx.
        by move: hx; rewrite (@slice_manifold_extend_outside x hNot).
      by split=> //; exact: (hOn x hb).1 hx.
    + by move=> [hb hf]; exact: (hOn x hb).2 hf.
  by rewrite hEq.
Qed.
End SliceManifoldBorel.
