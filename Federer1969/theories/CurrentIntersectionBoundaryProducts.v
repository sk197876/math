(** Federer (1969), 4.1.8, p. 360, and 4.3.20, p. 460.
    Align the original product boundary in the degrees used
    by the original subtraction slices. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentBoundary CurrentDegreeTransport
  CurrentBoundaryDegreeTransport CurrentDegreeTransportComposition
  CurrentAmbientCartesianProduct CurrentAmbientProductBoundaryAll.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** The degree on the first boundary product in Federer (1969),
    4.1.8, p. 360, and 4.3.20, p. 460. *)
Lemma current_intersection_boundary_first_degree n i j d :
  (i.+1+j.+1 = d.+1+n)%N -> (i+j.+1 = d+n)%N.
Proof.
rewrite (addSn i j.+1) (addSn d n) => e.
exact: (congr1 predn e).
Qed.

(** The degree on the second boundary product in Federer (1969),
    4.1.8, p. 360, and 4.3.20, p. 460. *)
Lemma current_intersection_boundary_second_degree n i j d :
  (i.+1+j.+1 = d.+1+n)%N -> (i.+1+j = d+n)%N.
Proof.
rewrite (addnS i.+1 j) (addSn d n) => e.
exact: (congr1 predn e).
Qed.

(** The degree of the first boundary product when the right factor
    has degree zero, Federer (1969), 4.1.8, p. 360. *)
Lemma current_intersection_boundary_zero_right_degree n i d :
  (i.+1+0 = d.+1+n)%N -> (i+0 = d+n)%N.
Proof.
rewrite (addSn i 0) (addSn d n) => e.
exact: (congr1 predn e).
Qed.

(** The degree of the second boundary product when the left factor
    has degree zero, Federer (1969), 4.1.8, p. 360. *)
Lemma current_intersection_boundary_zero_left_degree n j d :
  (0+j.+1 = d.+1+n)%N -> (0+j = d+n)%N.
Proof.
rewrite (addnS 0 j) (addSn d n) => e.
exact: (congr1 predn e).
Qed.

Section CurrentIntersectionBoundaryProducts.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation M := (n+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation U i := (@setT (X i)).
Local Notation hU i := (fun x : X i => fun _ : True =>
  @norm_full_domain_interior R (X i) (N i) x).
Local Notation C i k := (@current_space R h2 i (U i) (hU i) k).
Local Notation bd i k := (@current_boundary R h2 i k (U i) (hU i)).
Local Notation Tr a b e := (@current_degree_transport R h2 M (U M) (hU M) a b e).
Local Notation Raw i j := (@current_ambient_cartesian_product R h2 n n i j).
Local Notation Pair i j d e S T := (Tr (i+j)%N (d+n)%N e (Raw i j S T)).

Local Lemma intersection_align_boundary a b c (e : a=b.+1)
    (e' : a=c.+1) (u : b=c) (P : C M a) :
  bd M c (Tr a c.+1 e' P) = Tr b c u (bd M b (Tr a b.+1 e P)).
Proof.
rewrite (@current_boundary_degree_transport R h2 M (U M) (hU M) b c u
  (Tr a b.+1 e P)).
rewrite (@current_degree_transport_composition R h2 M (U M) (hU M)
  a b.+1 c.+1 e (congr1 (fun k : nat => k.+1) u) P).
by rewrite (Prop_irrelevance e' (eq_trans e (congr1 (fun k : nat => k.+1) u))).
Qed.

(** Source for [current_intersection_product_boundary]:
    the original two-term product boundary, Federer (1969),
    4.1.8, p. 360, in the degrees of 4.3.20, p. 460. *)
Theorem current_intersection_product_boundary i j d
    (e : (i.+1+j.+1=d.+1+n)%N) (S : C n i.+1) (T : C n j.+1) :
  bd M (d+n)%N (Pair i.+1 j.+1 d.+1 e S T) =
    Pair i j.+1 d (current_intersection_boundary_first_degree e) (bd n i S) T +
    (-1:R)^+i.+1 *:
      Pair i.+1 j d (current_intersection_boundary_second_degree e) S (bd n j T).
Proof.
pose eL := current_intersection_boundary_first_degree e.
pose eR := current_intersection_boundary_second_degree e.
pose a := (i.+1+j)%N.
pose b := (i+j.+1)%N.
pose u : b=a := eq_trans (addnS i j) (esym (addSn i j)).
rewrite (@intersection_align_boundary (i.+1+j.+1)%N a (d+n)%N
  (addnS i.+1 j) e eR (Raw i.+1 j.+1 S T)).
rewrite (@current_ambient_product_boundary_both R h2 n n i j S T).
rewrite (linD (hom_linear (Tr a (d+n)%N eR)))
  (linZ (hom_linear (Tr a (d+n)%N eR))).
rewrite (@current_degree_transport_composition R h2 M (U M) (hU M)
  b a (d+n)%N u eR (Raw i j.+1 (bd n i S) T)).
by rewrite (Prop_irrelevance (eq_trans u eR) eL).
Qed.

(** Source for [current_intersection_product_boundary_zero_right]:
    the one-term product boundary, Federer (1969), 4.1.8, p. 360,
    with the second factor in degree zero. *)
Theorem current_intersection_product_boundary_zero_right i d
    (e : (i.+1+0=d.+1+n)%N) (S : C n i.+1) (T : C n 0%N) :
  bd M (d+n)%N (Pair i.+1 0%N d.+1 e S T) =
    Pair i 0%N d (current_intersection_boundary_zero_right_degree e) (bd n i S) T.
Proof.
rewrite (@intersection_align_boundary (i.+1+0)%N (i+0)%N (d+n)%N
  (addSn i 0) e (current_intersection_boundary_zero_right_degree e) (Raw i.+1 0%N S T)).
by rewrite (@current_ambient_product_boundary_left R h2 n n i S T).
Qed.

(** Source for [current_intersection_product_boundary_zero_left]:
    the one-term product boundary, Federer (1969), 4.1.8, p. 360,
    with the first factor in degree zero. *)
Theorem current_intersection_product_boundary_zero_left j d
    (e : (0+j.+1=d.+1+n)%N) (S : C n 0%N) (T : C n j.+1) :
  bd M (d+n)%N (Pair 0%N j.+1 d.+1 e S T) =
    Pair 0%N j d (current_intersection_boundary_zero_left_degree e) S (bd n j T).
Proof.
rewrite (@intersection_align_boundary (0+j.+1)%N (0+j)%N (d+n)%N
  (addnS 0 j) e (current_intersection_boundary_zero_left_degree e) (Raw 0%N j.+1 S T)).
by rewrite (@current_ambient_product_boundary_right R h2 n n j S T).
Qed.
End CurrentIntersectionBoundaryProducts.
