(** MK2, Lemma 5.3. Orthogonal coordinates split squared distance
    to a graph into the base and normal squared distances. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities AdjointUP AdjointLaws AdjointCriteria OrthogonalMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ConvexGraphCoordinates.
Variables (R : realType) (n m k : nat).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation Z := (R_n R k).
Local Notation P := (@euclidean_inner_product R n).
Local Notation B := (@euclidean_inner_product R m).
Local Notation C := (@euclidean_inner_product R k).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation hC := (@euclidean_inner_productP R k).
Local Notation N := (inner_norm hP).
Local Notation NY := (inner_norm hB).
Local Notation NZ := (inner_norm hC).

Lemma mk2_orthogonal_graph_splitting (p : Hom X Y) (q : Hom X Z) (j : Hom Y X) (e : Hom Z X) :
  is_orthogonal_map B P (hom_as_linear j) -> is_orthogonal_map C P (hom_as_linear e) ->
  is_adjoint B P (hom_as_linear j) (hom_as_linear p) ->
  is_adjoint C P (hom_as_linear e) (hom_as_linear q) ->
  (forall z, q z = 0 <-> range j z) ->
  let W (v : Y -> Z) x := j x+e (v x) in
  [ /\ cancel j p, cancel e q, (forall v x, p (W v x) = x /\ q (W v x) = v x),
    (forall z, z = j (p z)+e (q z)) &
    (forall z, N z ^+2 = NY (p z)^+2+NZ (q z)^+2) ].
Proof.
move=> hj he hPj hQe hKer W.
have hpj : cancel j p := (orthogonal_iff_adjoint_left_inverse hB hPj).1 hj.
have hqe : cancel e q := (orthogonal_iff_adjoint_left_inverse hC hQe).1 he.
have hqj u : q (j u) = 0 by apply/hKer; exists u.
have hpe v : p (e v) = 0.
  apply: (@inner_vectors_ext R Y B hB)=> u.
  change (B u (hom_as_linear p (e v)) = B u 0).
  rewrite hPj (inner_symmetric hP) (bil0r (inner_bilinear hB)).
  change (P ((hom_as_linear e) v) (j u) = 0).
  rewrite -hQe; change (C v (q (j u)) = 0).
  by rewrite hqj (bil0r (inner_bilinear hC)).
have hW v x : p (W v x) = x /\ q (W v x) = v x.
  by rewrite /W (linD (hom_linear p)) (linD (hom_linear q)) hpe hqj hpj hqe addr0 add0r.
have hSplit z : z = j (p z)+e (q z).
  pose a := z-(j (p z)+e (q z)).
  have hqa : q a=0 by rewrite /a (linB (hom_linear q)) (linD (hom_linear q)) hqj hqe add0r subrr.
  have hpa : p a=0 by rewrite /a (linB (hom_linear p)) (linD (hom_linear p)) hpj hpe addr0 subrr.
  have [u _ hU] := (hKer a).1 hqa.
  have hu : u=0 by rewrite -[u](hpj u) hU hpa.
  have ha : a=0 by rewrite -hU hu (lin0 (hom_linear j)).
  by apply/eqP; move/eqP: ha; rewrite /a subr_eq0.
split=> // z.
have hSum := congr1 (fun w=>N w ^+2) (hSplit z).
rewrite hSum !inner_norm_sqr.
rewrite (bilDl (inner_bilinear hP)) !(bilDr (inner_bilinear hP)).
have hCross u v : P (j u) (e v)=0 by rewrite -(hPj u (e v)); change (B u (p (e v))=0);
  rewrite hpe (bil0r (inner_bilinear hB)).
rewrite (inner_symmetric hP (e (q z)) (j (p z))) !hCross addr0 add0r.
have hjP : P (j (p z)) (j (p z)) = B (p z) (p z) := hj (p z) (p z).
have heQ : P (e (q z)) (e (q z)) = C (q z) (q z) := he (q z) (q z).
by rewrite hjP heQ.
Qed.
End ConvexGraphCoordinates.
