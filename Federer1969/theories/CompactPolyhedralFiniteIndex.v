(** Federer (1969), 4.1.32, p. 393: finitely
    many defining inequalities may use any original finite
    index. Reindex through the already existing finite
    enumeration to the independent ordinal-index definition.
    This is a supporting membership law, not a chosen
    region or triangulation.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct PolyhedralConvexCellDefinitions.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [compact_polyhedral_region_finite_index]: a
    compact region defined by a finite family of original
    linear inequalities satisfies the literal definition in
    4.1.32, p. 393, including an empty finite family. *)
Theorem compact_polyhedral_region_finite_index (R:realType) m (I:finType)
    (W:set (R_n R m)) (a:I->Hom (R_n R m) R^o) (c:I->R):
  @compact (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R m))) W->
  (forall x,W x<->forall i,a i x<=c i)->is_compact_polyhedral_region W.
Proof.
move=>hCompact hW;split;first exact:hCompact.
exists #|I|,(fun i=>a (enum_val i)),(fun i=>c (enum_val i)).
move=>x;split.
- move=>hx i;exact:(hW x).1 hx (enum_val i).
- move=>hSides;apply:(hW x).2=>i.
  have h:=hSides (enum_rank i);by rewrite enum_rankK in h.
Qed.
