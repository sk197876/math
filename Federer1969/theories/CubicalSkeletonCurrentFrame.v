(** Federer (1969), 4.2.5, p. 402: the linear algebra of the oriented
    cubes [H^m restricted W'(z)] wedge e_lambda with z in Z^n_m, lambda
    in Lambda(n,m) and im lambda = {i : z_i is even}.  Proved here: every
    z in Z^n_m admits such a lambda; the affine chart L_z of
    CubicalSkeletonCurrentChart.v satisfies L_z(u) = z + D(u), where the
    linear map D : R^m -> R^n sends e_j to e_(lambda(j)); the map D is
    orthogonal, J_m D = 1 and [wedge_m D](e_1 wedge ... wedge e_m) =
    e_lambda; the m-vector e_lambda is simple with |e_lambda| = 1, and
    its associated subspace is {v : v_i = 0 whenever z_i is odd}. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom ModuleQuotient SubspaceCarrier RealNormUP
  NormMetric NormDifferentialUP NormDifferentialLinear
  NormDifferentialArithmetic NormOpenDomainLaws NormBoundedLinearTopology
  InnerNorm InnerMetric InnerOwnNormTopology HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanLinearMaps CoordinateProjection EuclideanCoordinateHom
  CurrentEuclideanLinearSmooth EuclideanStiefelInnerSplitting
  OrthonormalFamilies OrthogonalMaps OrthogonalBasisCriteria ExteriorGrading
  ExteriorMaps ExteriorNorm FiniteExteriorPowers GradedComponents
  ExteriorAlgebra ExteriorIndices LambdaComplements ExteriorOperatorEstimate
  EuclideanLinearJacobian EuclideanOrthonormalJacobian
  EuclideanExteriorWordSmooth EuclideanExteriorWordEvaluation
  EuclideanExteriorWordImage EuclideanExteriorFrameFibres AssociatedSubspace
  CubicalSkeletonParity CubicalSkeleton CubicalSkeletonTopology
  CubicalSkeletonStrata CubicalRetractionGeometry
  CubicalSkeletonCurrentChart.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CubicalSkeletonCurrentFrame.
Variable R : realType.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Variable z : X.
Hypothesis hz : cubical_lattice n m z.
Variable lam : Lambda n m.
Hypothesis hlam : forall i : 'I_n, (i \in val lam) = cubical_even (z i).
Local Notation e_lam := (e_lambda (@coordinate_basis R n) (val lam)).
Local Notation L := (@cubical_cube_chart R n m z).

(** Source for [cubical_lambda_indices]: supporting lemma; the increasing
    enumeration of im lambda is the increasing enumeration of {i : z_i is even}
    used by the chart L_z, Federer 4.2.5, p. 402 ("im lambda = {i: z_i is
    even}"). *)
Lemma cubical_lambda_indices :
  [seq val i | i <- val lam] = cubical_even_indices z.
Proof.
apply: (irr_sorted_eq ltn_trans ltnn); first exact: (valP lam).
  have -> : cubical_even_indices z =
      [seq val i | i <- enum [set i : 'I_n | cubical_even (z i)]%SET].
    rewrite /cubical_even_indices; congr (map _ _); apply: eq_enum=> i.
    by rewrite !inE.
  exact: ordinal_set_sorted.
move=> a; apply/mapP/mapP=> -[i hi ->]; exists i=> //.
  by rewrite mem_enum inE -hlam.
by rewrite hlam; move: hi; rewrite mem_enum inE.
Qed.

(** Source for [cubical_lambda_nth]: supporting lemma; the j-th index i with z_i
    even is lambda(j), Federer 4.2.5, p. 402. *)
Lemma cubical_lambda_nth (j : 'I_m) :
  nth 0%N (cubical_even_indices z) j = val (tnth (val lam) j).
Proof.
rewrite -cubical_lambda_indices (nth_map (tnth (val lam) j)) ?size_tuple //.
by rewrite -tnth_nth.
Qed.

(** Source for [cubical_chart_linear]: the linear map D : R^m -> R^n
    with D(e_j) = e_(lambda(j)) for j = 1, ..., m, the differential of
    the chart L_z, Federer 4.2.5, p. 402. *)
Definition cubical_chart_linear : Hom Y X :=
  coordinate_hom (fun j : 'I_m => @coordinate_basis R n (tnth (val lam) j)).

Local Notation D := cubical_chart_linear.

(** Source for [cubical_chart_linear_basis]: supporting lemma; D(e_j) =
    e_(lambda(j)), Federer 4.2.5, p. 402. *)
Lemma cubical_chart_linear_basis (j : 'I_m) :
  D (@coordinate_basis R m j) = @coordinate_basis R n (tnth (val lam) j).
Proof.
rewrite /D coordinate_homE (bigD1 j) //= /coordinate_basis ffunE eqxx scale1r.
rewrite big1 ?addr0 // => i hi.
by rewrite ffunE (negbTE hi) scale0r.
Qed.

(** Source for [cubical_chart_decomposition]: supporting lemma; L_z(u) = z +
    D(u) for u in R^m, Federer 4.2.5, p. 402. *)
Lemma cubical_chart_decomposition u : L u = z + D u.
Proof.
apply/ffunP=> i; rewrite /cubical_cube_chart /D !ffunE coordinate_homE.
rewrite sum_ffunE; congr (_ + _); apply: eq_bigr=> j _.
rewrite cubical_lambda_nth !ffunE /GRing.scale /=.
rewrite (val_eqE (tnth (val lam) j) i) (eq_sym (tnth (val lam) j) i).
by case: (i == tnth (val lam) j); rewrite ?mulr1n ?mulr0n.
Qed.

(** Source for [cubical_lambda_uniq_eq]: supporting lemma; lambda is univalent,
    since the members of Lambda(n,m) are increasing maps (Federer 1.3.2, p. 15);
    used for 4.2.5, p. 402. *)
Lemma cubical_lambda_uniq_eq (i j : 'I_m) :
  (tnth (val lam) i == tnth (val lam) j) = (i == j).
Proof.
have x0 : 'I_n := tnth (val lam) i.
by rewrite !(tnth_nth x0) nth_uniq ?size_tuple ?(Lambda_uniq lam).
Qed.

(** Source for [cubical_chart_linear_orthogonal]: supporting lemma; D is
    orthogonal, Federer 4.2.5, p. 402. *)
Lemma cubical_chart_linear_orthogonal :
  is_orthogonal_map (@euclidean_inner_product R m)
    (@euclidean_inner_product R n) (hom_as_linear D).
Proof.
apply: (@orthogonal_map_basis_criterion R Y X _ _
  (@euclidean_inner_productP R m) (@euclidean_inner_productP R n) m
  (@coordinate_basis R m) (@coordinate_basisP R m)
  (@euclidean_coordinate_orthonormal_family R m)).
move=> i j.
change (euclidean_inner_product (D (@coordinate_basis R m i))
  (D (@coordinate_basis R m j)) = (if i == j then 1 else 0)).
rewrite !cubical_chart_linear_basis euclidean_inner_basis /coordinate_basis.
by rewrite ffunE cubical_lambda_uniq_eq eq_sym.
Qed.

(** Source for [cubical_chart_linear_word]: supporting lemma; D(e_1) wedge ...
    wedge D(e_m) = e_lambda, Federer 4.2.5, p. 402. *)
Lemma cubical_chart_linear_word :
  e_lambda (fun j : 'I_m => D (@coordinate_basis R m j)) (ord_tuple m) = e_lam.
Proof.
apply: val_inj.
change (component_val
  (e_lambda (fun j : 'I_m => D (@coordinate_basis R m j)) (ord_tuple m)) =
  component_val e_lam).
rewrite !e_lambdaE; congr (exterior_word _).
rewrite -[in LHS](map_tnth_enum (ord_tuple m)).
rewrite -[in RHS](map_tnth_enum (val lam)) -!map_comp.
apply: eq_map=> j.
change (D (@coordinate_basis R m (tnth (ord_tuple m) j)) =
  @coordinate_basis R n (tnth (val lam) j)).
by rewrite tnth_ord_tuple cubical_chart_linear_basis.
Qed.

(** Source for [cubical_chart_linear_frame]: supporting lemma; [wedge_m D](e_1
    wedge ... wedge e_m) = e_lambda, the m-vector of the area formula of 4.1.25
    (p. 383) for L_z, Federer 4.2.5, p. 402. *)
Lemma cubical_chart_linear_frame : euclidean_exterior_word_map D = e_lam.
Proof.
rewrite euclidean_exterior_word_mapE exterior_map_indexed_product.
exact: cubical_chart_linear_word.
Qed.

(** Source for [cubical_lambda_simple_unit]: supporting lemma; e_lambda is
    simple and |e_lambda| = 1, as an orientation in 4.1.31 (p. 389) must be,
    Federer 4.2.5, p. 402. *)
Lemma cubical_lambda_simple_unit :
  simple e_lam /\ exterior_norm (euclidean_two_nonzero R)
    (@euclidean_inner_productP R n) e_lam = 1.
Proof.
rewrite -cubical_chart_linear_frame.
exact: euclidean_exterior_word_frame_unit cubical_chart_linear_orthogonal.
Qed.

(** Source for [cubical_chart_linear_jacobian]: supporting lemma; J_m D = 1,
    Federer 4.2.5, p. 402. *)
Lemma cubical_chart_linear_jacobian :
  @euclidean_linear_jacobian R m n m D = 1.
Proof.
rewrite (euclidean_jacobian_orthonormal_frame D
  (@euclidean_coordinate_orthonormal_family R m)) cubical_chart_linear_word.
exact: cubical_lambda_simple_unit.2.
Qed.

(** Source for [cubical_lambda_associated]: supporting lemma; the subspace
    associated with e_lambda is {v : v_i = 0 whenever z_i is odd}, the direction
    of the affine plane containing W'(z), Federer 4.2.5, p. 402. *)
Lemma cubical_lambda_associated v :
  FedererSimple.T e_lam v <-> forall i, cubical_odd (z i) -> v i = 0.
Proof.
rewrite -cubical_chart_linear_frame.
rewrite (euclidean_exterior_frame_associated_range
  cubical_chart_linear_orthogonal v).
split.
- move=> [u <-] i hi.
  have hD : D u = L u - z.
    by rewrite cubical_chart_decomposition addrAC subrr add0r.
  have -> : D u i = (L u - z) i by rewrite hD.
  have -> : (L u - z) i = L u i - z i by rewrite !ffunE.
  by rewrite (cubical_cube_chart_odd hz u (cubical_odd_even hi)) subrr.
- move=> hv.
  have [hzi _] := cubical_lattice_integer hz.
  have hx i : ~~ cubical_even (z i) -> (z + v) i = z i.
    move=> he; have hodd : cubical_odd (z i).
      by have := cubical_int_parity (hzi i); rewrite (negbTE he).
    by rewrite ffunE (hv i hodd) addr0.
  have [u [hu _]] := cubical_cube_chart_surjective hz hx.
  by exists u; apply: (addrI z); rewrite -cubical_chart_decomposition hu.
Qed.

End CubicalSkeletonCurrentFrame.

(** Source for [cubical_lambda_set_mem]: supporting lemma; the condition "im
    lambda = {i: z_i is even}" of Federer 4.2.5, p. 402, means that i belongs to
    lambda exactly when z_i is even. *)
Lemma cubical_lambda_set_mem (R : realType) n m (z : R_n R n)
    (lam : Lambda n m) :
  Lambda_set lam = [set i : 'I_n | cubical_even (z i)]%SET ->
  forall i : 'I_n, (i \in val lam) = cubical_even (z i).
Proof.
move=> h i; have := congr1 (fun S : {set 'I_n} => i \in S) h.
by rewrite /Lambda_set !inE.
Qed.

(** Source for [cubical_lambda_exists]: supporting lemma; for z in Z^n_m there
    is lambda in Lambda(n,m) (1.3.2, p. 15) with im lambda = {i : z_i is even},
    so that every z in Z^n_m has an oriented cube in Federer 4.2.5, p. 402. *)
Lemma cubical_lambda_exists (R : realType) n m (z : R_n R n) :
  cubical_lattice n m z ->
  exists lam : Lambda n m,
    Lambda_set lam = [set i : 'I_n | cubical_even (z i)]%SET.
Proof.
move=> [hc _].
have hS : #|[set i : 'I_n | cubical_even (z i)]%SET| = m.
  by rewrite -hc; apply: eq_card=> i; rewrite !inE.
exact: Lambda_set_surjective hS.
Qed.
