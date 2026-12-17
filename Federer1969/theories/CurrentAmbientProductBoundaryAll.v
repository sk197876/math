(** Federer (1969), 4.1.8, p. 360. The three boundary
    cases for the original Cartesian product, expressed on
    the full ambient space as used in 4.3.20, pp. 460 and 463. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets reals.
From Federer Require Import Hom Bilinear NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanBlockCoordinates EuclideanCartesianMap
  CurrentSpaces CurrentBoundary CurrentSupportLinearUnion CurrentCartesianDomain
  CurrentAmbientCartesianProduct CurrentAmbientCartesianSupport
  CurrentDomainTransport CurrentDegreeTransport CurrentDegreeTransportIdentity CurrentDegreeTransportSupport
  CurrentCartesianBoundaryFirstZero CurrentCartesianBoundarySecondZero CurrentCartesianBoundaryPositiveAligned.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentAmbientBoundaryAvoids.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation U := (@setT X).
Local Notation hU := (fun x : X => fun _ : True =>
  @norm_full_domain_interior R X (inner_norm (@euclidean_inner_productP R n)) x).
Local Notation C i := (@current_space R h2 n U hU i).
Local Notation supp i := (@current_support R h2 n U hU i).
Local Notation bd i := (@current_boundary R h2 n i U hU).
Local Notation transport i j e := (@current_degree_transport R h2 n U hU i j e).

(** Source for [current_ambient_boundary_avoids]: the two
    support conditions of Federer 4.3.20, p. 463. In degree
    zero the condition is automatic. *)
Definition current_ambient_boundary_avoids i (T : C i) (x : X) : Prop :=
  match i as j return C j -> Prop with
  | 0%N => fun _ => True
  | j.+1 => fun S => ~ supp j (bd j S) x
  end T.

(** Changing the index by equality preserves the original
    support condition, Federer 4.3.20, p. 463. *)
Lemma current_ambient_boundary_avoids_transport i j (e : i=j) (T : C i) x :
  current_ambient_boundary_avoids (transport i j e T) x <->
  current_ambient_boundary_avoids T x.
Proof. by case: j / e; rewrite current_degree_transport_identity. Qed.
End CurrentAmbientBoundaryAvoids.

Section CurrentAmbientProductBoundaryAll.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables m n : nat.
Local Notation d := (m+n)%N.
Local Notation X j := (R_n R j).
Local Notation N j := (inner_norm (@euclidean_inner_productP R j)).
Local Notation Full j := (@setT (X j)).
Local Notation hFull j := (fun x : X j => fun _ : True => @norm_full_domain_interior R (X j) (N j) x).
Local Notation A := (@euclidean_cartesian_set R m n (Full m) (Full n)).
Local Notation hA := (@current_cartesian_domain_open R m n (Full m) (Full n) (hFull m) (hFull n)).
Local Notation C j i := (@current_space R h2 j (Full j) (hFull j) i).
Local Notation S i := (@current_space R h2 d A hA i).
Local Notation P i j := (@current_ambient_cartesian_product R h2 m n i j).
Local Notation bd j i := (@current_boundary R h2 j i (Full j) (hFull j)).
Local Notation supp j i := (@current_support R h2 j (Full j) (hFull j) i).
Local Notation avoids j i := (@current_ambient_boundary_avoids R h2 j i).
Local Notation split_point := (@euclidean_block_split R m n).
Local Notation domain i := (@current_domain_transport R h2 d A hA
  (Full d) (@current_cartesian_full_domain R m n) (hFull d) i).
Local Notation degree i j e := (@current_degree_transport R h2 d (Full d) (hFull d) i j e).
Local Notation degree_sub i j e := (@current_degree_transport R h2 d A hA i j e).

Local Lemma ambient_product_domain_degree i j (e : i=j) (Q : S i) :
  degree i j e (domain i Q) = domain j (degree_sub i j e Q).
Proof. by case: j / e; rewrite !current_degree_transport_identity. Qed.

(** Source for [current_ambient_product_boundary_left]: the
    positive left factor and zero-degree right factor in
    Federer 4.1.8, p. 360. *)
Lemma current_ambient_product_boundary_left i (Q : C m i.+1) (T : C n 0%N) :
  bd d (i+0)%N (degree _ _ (addSn i 0) (P i.+1 0%N Q T)) = P i 0%N (bd m i Q) T.
Proof.
rewrite /current_ambient_cartesian_product ambient_product_domain_degree -current_domain_transport_boundary.
by rewrite (@current_cartesian_boundary_first_zero R h2 m n (Full m) (Full n) (hFull m) (hFull n)).
Qed.

(** Source for [current_ambient_product_boundary_right]: the
    zero-degree left factor and positive right factor in
    Federer 4.1.8, p. 360. *)
Lemma current_ambient_product_boundary_right j (Q : C m 0%N) (T : C n j.+1) :
  bd d (0+j)%N (degree _ _ (addnS 0 j) (P 0%N j.+1 Q T)) = P 0%N j Q (bd n j T).
Proof.
rewrite /current_ambient_cartesian_product ambient_product_domain_degree -current_domain_transport_boundary.
by rewrite (@current_cartesian_boundary_second_zero R h2 m n (Full m) (Full n) (hFull m) (hFull n)).
Qed.

(** Source for [current_ambient_product_boundary_both]: the
    signed product boundary with two positive degrees in
    Federer 4.1.8, p. 360. *)
Lemma current_ambient_product_boundary_both i j (Q : C m i.+1) (T : C n j.+1) :
  bd d (i.+1+j)%N (degree _ _ (addnS i.+1 j) (P i.+1 j.+1 Q T)) =
    degree _ _ (eq_trans (addnS i j) (esym (addSn i j))) (P i j.+1 (bd m i Q) T) +
    (-1:R)^+i.+1 *: P i.+1 j Q (bd n j T).
Proof.
rewrite /current_ambient_cartesian_product !ambient_product_domain_degree -current_domain_transport_boundary.
rewrite (@current_cartesian_boundary_positive_aligned R h2 m n (Full m) (Full n) (hFull m) (hFull n)).
by rewrite (linD (hom_linear (domain (i.+1+j)%N)))
  (linZ (hom_linear (domain (i.+1+j)%N))).
Qed.

(** Source for [current_ambient_product_boundary_avoids]: the
    support implication for Federer 4.3.20, p. 463, by the
    actual boundary and Cartesian support laws of 4.1.8,
    p. 360. Its coordinates need not be equal. *)
Lemma current_ambient_product_boundary_avoids i j (Q : C m i) (T : C n j) (w : X d) :
  (supp n j T (split_point w).2 -> avoids m i Q (split_point w).1) ->
  (supp m i Q (split_point w).1 -> avoids n j T (split_point w).2) ->
  avoids d (i+j)%N (P i j Q T) w.
Proof.
case: i j Q T=> [|i] [|j] Q T hQ hT; first exact Logic.I.
- apply: ((@current_ambient_boundary_avoids_transport R h2 d _ _
    (addnS 0 j) (P 0%N j.+1 Q T) w).1).
  change (~ supp d (0+j)%N (bd d (0+j)%N (degree _ _ (addnS 0 j) (P 0%N j.+1 Q T))) w).
  rewrite current_ambient_product_boundary_right current_ambient_cartesian_support.
  move=> [hX hY]; exact: (hT hX hY).
- apply: ((@current_ambient_boundary_avoids_transport R h2 d _ _
    (addSn i 0) (P i.+1 0%N Q T) w).1).
  change (~ supp d (i+0)%N (bd d (i+0)%N (degree _ _ (addSn i 0) (P i.+1 0%N Q T))) w).
  rewrite current_ambient_product_boundary_left current_ambient_cartesian_support.
  move=> [hX hY]; exact: (hQ hY hX).
apply: ((@current_ambient_boundary_avoids_transport R h2 d _ _
  (addnS i.+1 j) (P i.+1 j.+1 Q T) w).1).
change (~ supp d (i.+1+j)%N (bd d (i.+1+j)%N
  (degree _ _ (addnS i.+1 j) (P i.+1 j.+1 Q T))) w).
pose A1 := degree _ _ (eq_trans (addnS i j) (esym (addSn i j))) (P i j.+1 (bd m i Q) T).
pose A2 := P i.+1 j Q (bd n j T).
have e : bd d (i.+1+j)%N (degree _ _ (addnS i.+1 j) (P i.+1 j.+1 Q T)) =
    A1 + (-1:R)^+i.+1 *: A2 := current_ambient_product_boundary_both Q T.
rewrite e addrC=> hW.
have h := @current_support_linear_union R h2 d (i.+1+j)%N (Full d) (hFull d)
  ((-1:R)^+i.+1) A2 A1.
have [hRight|hLeft] := h w hW.
- rewrite /A2 current_ambient_cartesian_support in hRight.
  have hPair : supp m i.+1 Q (split_point w).1 /\ supp n j (bd n j T) (split_point w).2 := hRight.
  exact: (hT hPair.1 hPair.2).
rewrite /A1 current_degree_transport_support current_ambient_cartesian_support in hLeft.
have hPair : supp m i (bd m i Q) (split_point w).1 /\ supp n j.+1 T (split_point w).2 := hLeft.
exact: (hQ hPair.2 hPair.1).
Qed.
End CurrentAmbientProductBoundaryAll.
