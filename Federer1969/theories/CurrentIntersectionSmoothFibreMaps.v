(** Federer (1969), 4.3.20, p. 461. The translated diagonal
    g_z(x)=(x,x-z) and the change of variables (x,z) to (x,x-z)
    pull compact tests back to compact tests. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormRegularityOperations NormClassZeroTopology NormOpenDomainLaws
  NormDifferentialLinear NormDifferentialArithmetic NormDifferentialLocal
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanBlockCoordinates EuclideanBlockLinear EuclideanBlockLinearMaps
  CurrentEuclideanLinearSmooth CurrentIntersectionMaps ProperMapUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentIntersectionSmoothFibreMaps.
Variable R : realType.
Variable n : nat.
Local Notation M := (n+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation XT i := (real_norm_metric_space (hN i)).
Local Notation U i := (@setT (X i)).
Local Notation hU i := (fun x : X i => fun _ : True =>
  @norm_full_domain_interior R (X i) (N i) x).
Local Notation p := (@euclidean_first_block_map R n n).
Local Notation a := (@euclidean_first_injection_map R n n).
Local Notation b := (@euclidean_last_injection_map R n n).
Local Notation f := (@current_intersection_difference R n).
Local Notation g := (@current_intersection_diagonal R n).
Local Notation gz := (@current_intersection_shifted_diagonal R n).
Local Notation J := (@euclidean_block_join R n n).
Local Notation Class i j := (norm_class_all_orders (hN i) (hN j) (U i)).

Local Lemma intersection_proper_of_left_inverse i j (F : X i -> X j) (G : X j -> X i) :
  cancel F G -> continuous (F : XT i -> XT j) -> continuous (G : XT j -> XT i) ->
  @is_proper_map (XT i) (XT j) F.
Proof.
move=> hFG hF hG K hK.
have hClosed : @closed (XT i) (F @^-1` K).
  exact: ((@continuous_closedP (XT i) (XT j) F).1 hF _
    (compact_closed (@metric_hausdorff R (XT j)) hK)).
have hCompact := continuous_compact (continuous_subspaceT hG) hK.
have eK : F @^-1` K = (G @` K) `&` (F @^-1` K).
  apply/seteqP; split=> x.
  - move=> hx; split=> //; by exists (F x); last exact: hFG.
  - by move=> [_ hx].
suff h : @compact (XT i) ((G @` K) `&` (F @^-1` K)) by rewrite eK.
exact: compact_closedI hCompact hClosed.
Qed.

Local Lemma intersection_shifted_diagonal_affine z x : gz z x = g x+b (-z).
Proof.
rewrite current_intersection_diagonalE.
have h := @euclidean_block_join_linear R n n 1 (x,x) (0,-z).
rewrite !scale1r in h.
change (J (x+0,x-z) = J (x,x)+J (0,-z)) in h.
by rewrite addr0 in h.
Qed.

(** Source for [current_intersection_shifted_diagonal_smooth]:
    the affine parameterisation g_z of Federer 4.3.20, p. 461. *)
Lemma current_intersection_shifted_diagonal_smooth z : Class n M (gz z).
Proof.
move=> k.
have hLinear := @current_euclidean_linear_smooth R n M g (U n) (hU n) k.
have hConst := @norm_class_constant R (X n) (X M) (N n) (N M) (hN n) (hN M)
  (U n) (b (-z)) k (hU n).
apply: (norm_class_domain_agreement _ (norm_class_add hLinear hConst))=> x _.
exact: (esym (intersection_shifted_diagonal_affine z x)).
Qed.

(** Source for [current_intersection_shifted_diagonal_differential]:
    Dg_z=g in the exterior coefficient in Federer 4.3.20, p. 461,
    by differential linearity in 3.1.1(3), p. 210. *)
Lemma current_intersection_shifted_diagonal_differential z x :
  has_norm_differential (N n) (N M) (U n) (gz z) x g.
Proof.
have hLinear := @current_euclidean_linear_differential R n M g (U n) (hU n) x Logic.I.
have hConst := @norm_differential_constant R (X n) (X M) (N n) (N M) (hN n) (hN M)
  (U n) x (b (-z)) (hU n x Logic.I).
have h := @norm_differential_add R (X n) (X M) (N n) (N M) (hN M) (U n)
  g (fun _ => b (-z)) x g 0 hLinear hConst.
rewrite addr0 in h.
apply: (@norm_differential_domain_agreement R (X n) (X M) (N n) (N M) (hN n)
  (U n) (fun y => g y+b (-z)) (gz z) x g _ h)=> y _.
exact: (esym (intersection_shifted_diagonal_affine z y)).
Qed.

(** Source for [current_intersection_shifted_diagonal_proper]:
    the image under g_z in Federer 4.3.20, p. 461, admits the
    first projection as a continuous left inverse. *)
Lemma current_intersection_shifted_diagonal_proper z : @is_proper_map (XT n) (XT M) (gz z).
Proof.
apply: (@intersection_proper_of_left_inverse n M (gz z) p).
- move=> x; change ((euclidean_block_split (J (x,x-z))).1 = x).
  by rewrite euclidean_block_joinK.
- move=> x; exact: (@norm_class_zero_continuous_at R (X n) (X M) (N n) (N M) (hN n) (hN M)
    (U n) (gz z) x (norm_class_continuous (current_intersection_shifted_diagonal_smooth z 0%N)) Logic.I).
- move=> x; exact: (@norm_class_zero_continuous_at R (X M) (X n) (N M) (N n) (hN M) (hN n)
    (U M) p x (norm_class_continuous (@current_euclidean_linear_smooth R M n p (U M) (hU M) 0%N)) Logic.I).
Qed.

(** Source for [current_intersection_substitution_map]: the
    triangular substitution (x,z) to (x,x-z) in Federer 4.3.20,
    p. 461, as a linear map in the original coordinates. *)
Definition current_intersection_substitution_map : Hom (X M) (X M) :=
  hom_comp a p + hom_comp b f.
Local Notation H := current_intersection_substitution_map.

Lemma current_intersection_substitution_mapE x z : H (J (x,z)) = J (x,x-z).
Proof.
change (a (euclidean_block_split (J (x,z))).1 + b (f (J (x,z))) = J (x,x-z)).
rewrite euclidean_block_joinK current_intersection_differenceE.
have h := @euclidean_block_join_linear R n n 1 (x,0) (0,x-z).
rewrite !scale1r in h.
change (J (x+0,0+(x-z)) = J (x,0)+J (0,x-z)) in h.
by rewrite addr0 add0r in h; symmetry.
Qed.

(** Source for [current_intersection_substitution_proper]: the
    triangular substitution of Federer 4.3.20, p. 461, is its
    own inverse and is proper on the whole product. *)
Lemma current_intersection_substitution_proper : @is_proper_map (XT M) (XT M) H.
Proof.
have hH : continuous (H : XT M -> XT M).
  move=> w; exact: (@norm_class_zero_continuous_at R (X M) (X M) (N M) (N M) (hN M) (hN M)
    (U M) H w (norm_class_continuous (@current_euclidean_linear_smooth R M M H (U M) (hU M) 0%N)) Logic.I).
apply: (@intersection_proper_of_left_inverse M M H H _ hH hH)=> w.
rewrite -(euclidean_block_splitK w).
case: (euclidean_block_split w)=> x z.
by rewrite !current_intersection_substitution_mapE opprB addrCA subrr addr0.
Qed.
End CurrentIntersectionSmoothFibreMaps.
