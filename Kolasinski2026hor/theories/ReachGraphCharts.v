(** MK2, Corollary 3.17. The actual graph inclusion, its tangent
    map and its class-k graph charts. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric NormRegularity NormRegularityOperations
  NormOpenDomainLaws NormDifferentialUP NormDifferentialLinear NormDifferentialArithmetic
  ProductInnerDifferential NormFiniteLinearBound FiniteCoordinates FiniteNormLinearRangeClosed
  EuclideanBlockCoordinates EuclideanBlockLinear EuclideanBlockLinearMaps EuclideanBlockNorms
  NormLinearIsometryInverse NormDiffeomorphismUP NormSectionShearUP NormSectionShear
  EuclideanSubmanifoldUP DiffeomorphismPlaneSection SectionTangentImage TangentConeUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachGraphCharts.
Variables (R : realType) (m q : nat).
Local Notation V := (R_n R m).
Local Notation W := (R_n R q).
Local Notation X := (R_n R (m+q)).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation hW := (@euclidean_inner_productP R q).
Local Notation hX := (@euclidean_inner_productP R (m+q)).
Local Notation NV := (inner_norm hV).
Local Notation NW := (inner_norm hW).
Local Notation NX := (inner_norm hX).
Local Notation GV := (inner_norm_real_norm hV).
Local Notation GW := (inner_norm_real_norm hW).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation p := (@euclidean_first_block_map R m q).
Local Notation j := (@euclidean_first_injection_map R m q).
Local Notation e := (@euclidean_last_injection_map R m q).
Local Notation join := (@euclidean_block_join R m q).

(** The actual parametrisation iota and its differential in the
    first paragraph of the proof of Corollary 3.17. *)
Definition mk2_graph_inclusion (f : V -> W) (x : V) : X := join (x,f x).

Definition mk2_graph_differential (L : Hom V W) : Hom V X := j+hom_comp e L.

Lemma mk2_graph_inclusion_base (f : V -> W) x : p (mk2_graph_inclusion f x)=x.
Proof. exact (congr1 fst (@euclidean_block_joinK R m q (x,f x))). Qed.

Lemma mk2_split_graph_join (x : V) (y : W) : join (x,y) = j x+e y.
Proof.
have h := @euclidean_block_linear_decomposition R m q (join (x,y)).
have hP := congr1 fst (@euclidean_block_joinK R m q (x,y)).
have hQ := congr1 snd (@euclidean_block_joinK R m q (x,y)).
change (@euclidean_first_block R m q (join (x,y)) = x) in hP.
change (@euclidean_last_block R m q (join (x,y)) = y) in hQ.
by rewrite hP hQ in h.
Qed.

Lemma mk2_graph_differentialE (L : Hom V W) x : mk2_graph_differential L x=join (x,L x).
Proof. by rewrite /mk2_graph_differential hom_addE hom_compE mk2_split_graph_join. Qed.

Lemma mk2_graph_inclusion_class (A : set V) (f : V -> W) k :
  norm_class GV GW A f k -> norm_class GV GX A (mk2_graph_inclusion f) k.
Proof.
move=> hf.
have hInt x (hx : A x) : norm_domain_interior NV A x :=
  (@norm_class_continuous R V W NV NW GV GW A f k hf x hx).1.
have hj := @norm_linear_isometry_bounded R V X NV NX j (@euclidean_first_injection_norm R m q).
have he := @norm_linear_isometry_bounded R W X NW NX e (@euclidean_last_injection_norm R m q).
have hJ := @norm_class_linear R V X NV NX GV GX A j k hInt hj.
have hE := @norm_class_linear R W X NW NX GW GX setT e k
  (fun y _=>norm_full_domain_interior NW y) he.
have hEf := @norm_class_compose_on R V W X NV NW NX GV GW GX A setT f e k
  (fun _ _=>Logic.I) hf hE.
apply: (norm_class_domain_agreement _ (norm_class_add hJ hEf))=> x _.
by rewrite /mk2_graph_inclusion mk2_split_graph_join.
Qed.

Lemma mk2_graph_has_differential (A : set V) (f : V -> W) x (L : Hom V W) :
  has_norm_differential NV NW A f x L ->
  has_norm_differential NV NX A (mk2_graph_inclusion f) x (mk2_graph_differential L).
Proof.
move=> hD.
have hj := @norm_linear_isometry_bounded R V X NV NX j (@euclidean_first_injection_norm R m q).
have he := @norm_linear_isometry_bounded R W X NW NX e (@euclidean_last_injection_norm R m q).
have hJ := @norm_differential_linear R V X NV NX GV GX A x j (norm_differential_interior hD) hj.
have hEf := @norm_differential_postcompose_linear R V W X NV NW NX GV GW GX A f x L e he hD.
have hSum := norm_differential_add GX hJ hEf.
have hEq : (fun y => j y + e (f y)) = mk2_graph_inclusion f.
  apply: funext=> y; by rewrite /mk2_graph_inclusion mk2_split_graph_join.
by rewrite hEq in hSum.
Qed.

Lemma mk2_graph_tangent (A : set V) (f : V -> W) x (L : Hom V W) :
  has_norm_differential NV NW A f x L ->
  norm_tangent_cone NX (mk2_graph_inclusion f @` A) (mk2_graph_inclusion f x)=range (mk2_graph_differential L).
Proof.
move=> hL.
have hp := @norm_finite_linear_bounded R X V NX NV GX GV (m+q)
  (@coordinate_basis R (m+q)) (@coordinate_basisP R (m+q)) p.
have hClosed := @finite_norm_linear_range_closed R V X NX GX (m+q)
  (@coordinate_basis R (m+q)) (@coordinate_basisP R (m+q)) (mk2_graph_differential L).
exact: (@norm_section_tangent_image R V X NV NX GV GX A (mk2_graph_inclusion f) x
  (mk2_graph_differential L) p (mk2_graph_has_differential hL) hp
  (fun y _=>mk2_graph_inclusion_base f y) hClosed).
Qed.

Lemma mk2_graph_submanifold (A : set V) (f : V -> W) k :
  norm_class GV GW A f k -> @is_euclidean_submanifold R (m+q) m k (mk2_graph_inclusion f @` A).
Proof.
move=> hf z hz.
pose iota := mk2_graph_inclusion f.
pose M := iota @` A.
have hp := @norm_finite_linear_bounded R X V NX NV GX GV (m+q)
  (@coordinate_basis R (m+q)) (@coordinate_basisP R (m+q)) p.
have hj := @norm_linear_isometry_bounded R V X NV NX j (@euclidean_first_injection_norm R m q).
have hpj : cancel j p := @euclidean_first_block_injectionK R m q.
have hSection x (_ : A x) : p (iota x)=x := mk2_graph_inclusion_base f x.
pose S := @norm_section_shear R X V p j iota.
pose T := @norm_section_shear_inverse R X V p j iota.
have hD := @norm_section_shear_diffeomorphism R X V NX NV GX GV p j hp hj hpj
  A iota k (mk2_graph_inclusion_class hf) hSection.
have hSM : M `<=` [set y|A (p y)].
  move=> y [x hx <-]; change (A (p (iota x))).
  by rewrite hSection.
have hMap x (hx : A x) : S (iota x)=j x.
  by rewrite /S /norm_section_shear hSection // addrAC subrr add0r.
have hImage : S @` M = j @` A.
  apply/seteqP; split=> y.
  - move=> [w [x hx <-] <-]; exists x; first exact hx.
    exact: esym (hMap x hx).
  - move=> [x hx <-]; exists (iota x); first by exists x.
    exact: hMap x hx.
have hOpen : @relatively_open_set [the topologicalType of real_norm_metric_space GX] M M.
  exists setT; split; first exact: openT.
  by rewrite setIT.
exact: (@diffeomorphism_plane_section R (m+q) m k M M A (hom_as_linear p) (hom_as_linear j)
  S T z hpj hD hSM hImage hOpen hz).
Qed.
End ReachGraphCharts.
