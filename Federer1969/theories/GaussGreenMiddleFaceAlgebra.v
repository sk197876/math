(** Federer (1969), 4.1.31, p.391:
    the original middle-face vector
    e_2 wedge ... wedge e_n
    is simple, has Euclidean length
    one and is associated with
    the exact first-coordinate kernel.
    Reuse the original orthonormal-product
    and finite-span laws, including the
    empty product when j=0. *)
From mathcomp Require Import boolp all_boot all_order all_algebra
  functions classical_sets reals.
From Federer Require Import Hom Bilinear ModuleQuotient SubspaceCarrier
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanCoordinateTopology EuclideanStiefelInnerSplitting
  EuclideanBlockCoordinates EuclideanBlockLinearMaps
  CurrentCartesianCoordinateOrientation OrthonormalFamilies
  ExteriorGrading FiniteExteriorPowers ExteriorNorm AssociatedSubspace
  SimpleElementary SimpleProducts FiniteSpans
  GaussGreenHalfBoxProductGeometry GaussGreenMiddleFaceGeometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MiddleFaceAlgebra.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable j:nat.
Local Notation X:=(R_n R j.+1).
Local Notation e:=(fun i:'I_j=>@coordinate_basis R j.+1 (rshift 1%N i)).
Local Notation v:=(@gauss_green_middle_face_vector R j).
Local Notation EN:=(@exterior_norm R h2 X (@euclidean_inner_product R j.+1)
  (@euclidean_inner_productP R j.+1) j).

(** Source for [gauss_green_middle_face_orthonormal]:
    the transverse factors in the
    displayed face vector on p.391
    are the original last j
    members of the coordinate frame.
    See Federer 4.1.31, p. 391. *)
Lemma gauss_green_middle_face_orthonormal:
  orthonormal_family (@euclidean_inner_product R j.+1) e.
Proof.
move=>a b.
have h := @euclidean_coordinate_orthonormal_family R j.+1 (rshift 1%N a) (rshift 1%N b).
exact: (eq_trans h (congr1 (fun z:bool=>if z then (1:R) else 0)
  (@eq_rshift 1%N j a b))).
Qed.

(** Source for [gauss_green_middle_face_vector_simple]:
    literal simplicity of the original
    ordered face product, 4.1.31,
    p.391. At j=0 this
    is the exterior unit itself. *)
Theorem gauss_green_middle_face_vector_simple:simple v.
Proof. exact:(@product_simple R X j e). Qed.

(** Source for [gauss_green_middle_face_vector_unit]:
    Euclidean length one of the
    original face vector, 4.1.31,
    p.391, by the preceding
    orthonormal-product norm law. *)
Theorem gauss_green_middle_face_vector_unit:EN v= 1.
Proof.
exact:(@orthonormal_product_unit_norm R h2 X
  (@euclidean_inner_product R j.+1) (@euclidean_inner_productP R j.+1)
  j e gauss_green_middle_face_orthonormal).
Qed.

(** Source for [gauss_green_middle_face_span_synthesis]:
    the actual last-coordinate inclusion
    synthesizes precisely the transverse
    coordinate family of 4.1.31,
    p.391. No new exterior
    or coordinate algebra is constructed. *)
Lemma gauss_green_middle_face_span_synthesis (c:'I_j->R):
  (\sum_i c i*:e i)=@euclidean_last_injection_map R 1%N j
    (\sum_i c i*:@coordinate_basis R j i).
Proof.
rewrite linear_sum;apply:eq_bigr=>i _.
rewrite linearZ.
exact: (congr1 (fun u:X=>c i*:u) (esym (@current_cartesian_last_coordinate_basis R 1%N j i))).
Qed.

(** Source for [gauss_green_middle_face_span_iff]:
    the transverse span is exactly
    x_1=0 in 4.1.31, p.391.
    The original coordinate expansion and
    block decomposition give both directions,
    also when the transverse family
    is empty. *)
Lemma gauss_green_middle_face_span_iff (x:X):
  in_finite_span e x <-> x ord0=0.
Proof.
split.
- move=>[c ->];rewrite gauss_green_middle_face_span_synthesis.
  rewrite -(@gauss_green_first_block_coordinate R j
    (@euclidean_last_injection_map R 1%N j
      (\sum_i c i*:@coordinate_basis R j i))).
  change ((@euclidean_block_split R 1%N j (euclidean_block_join
    ((0:R_n R 1%N),\sum_i c i*:@coordinate_basis R j i))).1 ord0=0).
  by rewrite euclidean_block_joinK ffunE.
- move=>hFirst.
  pose y:=@euclidean_last_block_map R 1%N j x.
  have hFirstBlock:@euclidean_first_block_map R 1%N j x=0.
    apply/ffunP=>i;rewrite (ord1 i).
    change ((@euclidean_block_split R 1%N j x).1 ord0=(0:R_n R 1%N) ord0).
    by rewrite (@gauss_green_first_block_coordinate R j x) hFirst ffunE.
  have hDecomposition:=@euclidean_block_linear_decomposition R 1%N j x.
  change (x=@euclidean_first_injection_map R 1%N j
    (@euclidean_first_block_map R 1%N j x)+@euclidean_last_injection R 1%N j y) in hDecomposition.
  rewrite hFirstBlock linear0 add0r in hDecomposition.
  exists (fun i=>y i).
  rewrite gauss_green_middle_face_span_synthesis euclidean_coordinate_expansion.
  exact:hDecomposition.
Qed.

(** Source for [gauss_green_middle_face_vector_associated_plane]:
    the associated subspace of the
    exact middle-face vector is the
    first-coordinate kernel, as used in
    the orientation comparison of 4.1.31,
    p.391. This is the
    old product-associated-space theorem followed
    by the original coordinate-span calculation. *)
Theorem gauss_green_middle_face_vector_associated_plane:
  [set x:X|FedererSimple.T v x]=[set x:X|x ord0=0].
Proof.
have hNonzero:v!=0.
  by rewrite -(exterior_norm_eq0 h2 (@euclidean_inner_productP R j.+1))
    gauss_green_middle_face_vector_unit oner_eq0.
apply:funext=>x;apply:propext.
exact:(iff_trans (@product_associated_space R h2 X j e hNonzero x)
  (gauss_green_middle_face_span_iff x)).
Qed.
End MiddleFaceAlgebra.
