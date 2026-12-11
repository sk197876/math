(** Actual-space regressions for Federer (1969), 4.1.34,
    p. 394: an empty Lie graph, a nonzero bracket
    of constant and identity fields, and the full
    degree-zero exterior formula with value one.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormDifferentialLinear
  NormOpenDomainLaws NormRegularity NormRegularityOperations
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanScalarCoordinateMaps CoordinateProjectionVolume InnerNorm HilbertFormCompactness
  AlternatingForms AlternatingZero CurrentCoefficientNorms CurrentZeroCovectorMaps
  CurrentMapDifferential CurrentAboveDimension PartialFunctionUP PartialFunctionBasic
  LieProductSealed LieProductActual LieProducts.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [lie_empty_source_graph]: the original
    exact Lie domain stays empty, checking the open-set
    endpoint of Federer 4.1.34, p. 394. *)
Example lie_empty_source_graph (R:realType) n
    (alpha beta:R_n R n->R_n R n):
  @LieProduct.value R n set0 alpha beta=@partial_function_empty (R_n R n) (R_n R n).
Proof. exact:lie_product_empty_domain. Qed.

(** Source for [lie_zero_dimensional_complete_formula]:
    every positive-degree exterior covector on R^0
    is zero, so the complete original varying-field
    formula also vanishes, checking 4.1.34, p. 394. *)
Example lie_zero_dimensional_complete_formula (R:realType) (h2:(1+1:R)!=0)
    p (U:set (R_n R 0%N)) (psi:R_n R 0%N->A_m (R_n R 0%N) R^o p)
    (xi:'I_p.+1->R_n R 0%N->R_n R 0%N):
  norm_class (inner_norm_real_norm (@euclidean_inner_productP R 0%N))
    (@current_form_comass_real_norm R h2 0%N p) U psi 1%N->
  (forall i,norm_class (inner_norm_real_norm (@euclidean_inner_productP R 0%N))
    (inner_norm_real_norm (@euclidean_inner_productP R 0%N)) U (xi i) 1%N)->
  forall x,U x->@lie_exterior_field_rhs R 0%N p U psi xi x=0.
Proof.
move=>hPsi hXi x hx.
rewrite -(@federer_4_1_34_exterior R h2 0%N p U psi xi hPsi hXi x hx)
  (@current_coefficient_above_dimension R h2 0%N p.+1 (ltn0Sn p)
    (@lie_exterior_derivative R h2 0%N p U psi x)).
exact:form_zeroE.
Qed.

Section LieLineEndpointExamples.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Local Notation X:=(R_n R 1%N).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R 1%N)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R 1%N)).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x).
Local Notation e:=(@coordinate_basis R 1%N ord0).
(** Source for [identity]: the actual linear identity field, supporting the
    Lie-product identity in Federer 4.1.34, p. 394. *)
Local Definition identity:Hom X X:=@HomMap R X X (fun x=>x)
  (introT (asboolP _) (fun c x y=>erefl (c*:x+y))).
(** Source for [identity_bounded]: the identity has operator bound one,
    from the normed linear-map definition in 3.1.1, p. 209, supporting
    the actual-field example for 4.1.34, p. 394. *)
Local Lemma identity_bounded:norm_bounded_linear NX NX identity.
Proof. exists 1;split;first exact:ler01;move=>x;by rewrite mul1r. Qed.
(** Source for [constant_unit_class_one]: the constant coordinate field is
    of class one, by 3.1.11, p. 220, supporting 4.1.34, p. 394. *)
Local Lemma constant_unit_class_one:
  norm_class hNX hNX Full (fun _=>e) 1%N.
Proof. exact:(@norm_class_constant R X X NX NX hNX hNX Full e 1%N hFull). Qed.
(** Source for [identity_class_one]: the linear identity is of class one,
    by 3.1.11, p. 220, supporting 4.1.34, p. 394. *)
Local Lemma identity_class_one:
  norm_class hNX hNX Full identity 1%N.
Proof. exact:(@norm_class_linear R X X NX NX hNX hNX Full identity 1%N hFull identity_bounded). Qed.

(** Source for [lie_constant_identity_value]: the actual
    original bracket [e_1,id] is e_1, checking the
    order of D beta(alpha)-D alpha(beta) in
    Federer 4.1.34, p. 394. *)
Example lie_constant_identity_value x:
  @lie_product_vectorfield R 1%N Full (fun _=>e) identity x=e.
Proof.
have hConst:=@norm_differential_constant R X X NX NX hNX hNX Full x e (hFull x I).
have hId:=@norm_differential_linear R X X NX NX hNX hNX Full x identity
  (hFull x I) identity_bounded.
rewrite (@lie_product_vectorfield_value R 1%N Full (fun _=>e) identity
  constant_unit_class_one identity_class_one x I)
  (@current_map_differential_unique R 1%N 1%N Full (fun _=>e) x 0 hConst)
  (@current_map_differential_unique R 1%N 1%N Full identity x identity hId).
by rewrite hom_zeroE subr0.
Qed.

(** Source for [lie_constant_identity_nonzero]: the
    preceding actual bracket is nonzero, so the two
    original differential operators can fail to commute,
    as explained in Federer 4.1.34, p. 394. *)
Example lie_constant_identity_nonzero x:
  @lie_product_vectorfield R 1%N Full (fun _=>e) identity x<>0.
Proof.
rewrite lie_constant_identity_value=>hZero.
have h:=congr1 (fun v:X=>v ord0) hZero.
change ((@coordinate_basis R 1%N ord0) ord0=(0:X) ord0) in h.
rewrite /coordinate_basis !ffunE eqxx in h.
by have:=@oner_neq0 R;rewrite h eqxx.
Qed.

Local Notation hNY:=(@current_form_comass_real_norm R h2 1%N 0%N).
Local Notation psi:=(hom_comp (@current_scalar_zero_form R 1%N)
  (@euclidean_scalar_coordinate_map R 1%N ord0)).
(** Source for [coordinate_zero_form_class_one]: the actual scalar
    coordinate form is of class one, by 3.1.11, p. 220, supporting
    the degree-zero formula in 4.1.34, p. 394. *)
Local Lemma coordinate_zero_form_class_one:
  norm_class hNX hNY Full psi 1%N.
Proof.
apply:(@norm_class_linear R X (A_m X R^o 0%N) NX
  (@current_form_comass R h2 1%N 0%N) hNX hNY Full psi 1%N hFull).
exact:(norm_bounded_linear_compose
  (@euclidean_scalar_coordinate_bounded R 1%N ord0)
  (@current_scalar_zero_form_bounded R h2 1%N)).
Qed.

(** Source for [lie_zero_form_derivative_one]: the actual
    d of the scalar coordinate zero-form evaluates to
    one on e_1, checking p=0 in 4.1.34, p. 394. *)
Example lie_zero_form_derivative_one:
  @lie_exterior_derivative R h2 1%N 0%N Full psi (0:X) [tuple e] = 1.
Proof.
rewrite (@lie_exterior_zero_degree R h2 1%N Full psi
  coordinate_zero_form_class_one (fun _=>e) (0:X) I).
have hCoefficient:(fun y:X=>psi y [tuple])=
    (@euclidean_scalar_coordinate_map R 1%N ord0).
  apply:funext=>y; rewrite hom_compE.
  exact (@zero_formE R X R^o (@euclidean_scalar_coordinate_map R 1%N ord0 y) [tuple]).
rewrite hCoefficient /lie_scalar_operator.
have hD:=@norm_differential_linear R X R^o NX (fun c:R^o=>`|c|)
  hNX (@scalar_absolute_value_norm R) Full (0:X)
  (@euclidean_scalar_coordinate_map R 1%N ord0) (hFull (0:X) I)
  (@euclidean_scalar_coordinate_bounded R 1%N ord0).
rewrite (@lie_scalar_differential_unique R 1%N Full
  (@euclidean_scalar_coordinate_map R 1%N ord0) (0:X) _ hD).
change (e ord0 = 1); by rewrite /coordinate_basis ffunE eqxx.
Qed.

(** Source for [lie_zero_form_complete_rhs_one]: the
    complete original directional-plus-bracket expression
    has the same nonzero value in degree zero,
    checking the final theorem of 4.1.34, p. 394. *)
Example lie_zero_form_complete_rhs_one:
  @lie_exterior_field_rhs R 1%N 0%N Full psi (fun _ _=>e) (0:X) = 1.
Proof.
rewrite -(@federer_4_1_34_exterior R h2 1%N 0%N Full psi (fun _ _=>e)
  coordinate_zero_form_class_one (fun _=>constant_unit_class_one) (0:X) I).
have hTuple:[tuple (fun _:'I_1=>e) i|i<1]=[tuple e].
  by apply:eq_from_tnth=>i;rewrite tnth_mktuple (ord1 i) tnth0.
rewrite hTuple;exact:lie_zero_form_derivative_one.
Qed.
(** Source for [lie_line_coordinate_one_form_cancellation]: Federer
    4.1.34, p. 394. Apply the displayed exterior derivative formula
    to dx on the real line, the constant unit field and the identity
    field. The directional terms give one and the bracket term gives
    minus one. Their sum is the value of the zero two-form. *)
Example lie_line_coordinate_one_form_cancellation x :
  let dx := @euclidean_coordinate_covector R 1%N ord0 in
  let O := @lie_scalar_operator R 1%N Full in
  let fields := fun i : 'I_2 =>
    if i == ord0 then (fun _ : X => e) else (fun y : X => identity y) in
  O (fun _ => e) (fun y => dx [tuple identity y]) x -
    O identity (fun _ => dx [tuple e]) x = 1 /\
  - dx [tuple @lie_product_vectorfield R 1%N Full (fun _ => e) identity x] = -1 /\
  @lie_exterior_field_rhs R 1%N 1%N Full (fun _ => dx) fields x = 0.
Proof.
pose q := @euclidean_scalar_coordinate_map R 1%N ord0.
pose dx := @euclidean_coordinate_covector R 1%N ord0.
have hq : (fun y : X => dx [tuple identity y]) = q.
  apply: funext => y. by rewrite /dx euclidean_coordinate_covectorE.
have he : dx [tuple e] = 1.
  by rewrite /dx euclidean_coordinate_covectorE /coordinate_basis ffunE eqxx.
have hDq := @norm_differential_linear R X R^o NX (fun r : R^o => `|r|)
  hNX (@scalar_absolute_value_norm R) Full x q (hFull x I)
  (@euclidean_scalar_coordinate_bounded R 1%N ord0).
have hD1 := @norm_differential_constant R X R^o NX (fun r : R^o => `|r|)
  hNX (@scalar_absolute_value_norm R) Full x (1 : R^o) (hFull x I).
split.
- change (@lie_scalar_operator R 1%N Full (fun _ => e)
      (fun y => dx [tuple identity y]) x -
    @lie_scalar_operator R 1%N Full identity (fun _ => dx [tuple e]) x = 1).
  rewrite hq he /lie_scalar_operator
    (@lie_scalar_differential_unique R 1%N Full q x q hDq)
    (@lie_scalar_differential_unique R 1%N Full (fun _ => 1) x 0 hD1)
    hom_zeroE subr0.
  change (e ord0 = 1); by rewrite /coordinate_basis ffunE eqxx.
split.
- change (- dx [tuple @lie_product_vectorfield R 1%N Full (fun _ => e) identity x] = -1).
  by rewrite lie_constant_identity_value he.
pose fields (i : 'I_2) : X -> X :=
  if i == ord0 then (fun _ => e) else (fun y => identity y).
have hFields i : norm_class hNX hNX Full (fields i) 1%N.
  rewrite /fields. case: (i == ord0).
  - exact: constant_unit_class_one.
  - exact: identity_class_one.
have hForm := @norm_class_constant R X (A_m X R^o 1%N) NX
  (@current_form_comass R h2 1%N 1%N) hNX
  (@current_form_comass_real_norm R h2 1%N 1%N) Full dx 1%N hFull.
change (@lie_exterior_field_rhs R 1%N 1%N Full (fun _ => dx) fields x = 0).
rewrite -(@federer_4_1_34_exterior R h2 1%N 1%N Full (fun _ => dx) fields
    hForm hFields x I)
  (@current_coefficient_above_dimension R h2 1%N 2%N (ltnSn 1)
    (@lie_exterior_derivative R h2 1%N 1%N Full (fun _=>dx) x)).
exact: form_zeroE.
Qed.
End LieLineEndpointExamples.
