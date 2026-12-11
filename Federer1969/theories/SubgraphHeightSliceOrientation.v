(** Federer (1969), 4.5.9(12), p. 489. The signed Cartesian top
    orientation contracts by the last coordinate differential to the
    horizontal coordinate orientation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanBlockCoordinates EuclideanBlockLinearMaps
  FiniteCoordinates EuclideanCoordinateForms EuclideanScalarCoordinateMaps
  FiniteExteriorPowers AlgebraUP ExteriorAlgebra ExteriorGrading
  GradedComponents ExteriorMaps ExteriorHomogeneousProducts
  ExteriorAnticommutativity AlternatingForms AlternatingSum AlternatingProduct
  AlternatingUnit AlternatingZero Bilinear OneFormIdentification OneFormLinear
  OneFormProducts OneFormProductHead AnnihilatingBlockPairing LeftInterior
  LeftInteriorHom AlternatingExtension
  ScalarCoefficients CurrentCartesianVectorProduct
  CurrentCartesianCoordinateOrientation NormalTopForms.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section SubgraphHeightSliceOrientation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation N := (n + 1)%N.
Local Notation X := (R_n R N).
Local Notation Z := (R_n R n).
Local Notation iota := (@euclidean_first_injection_map R n 1).
Local Notation V := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Local Notation top := (e_lambda (@coordinate_basis R N) (ord_tuple N)).
Local Notation v := (@coordinate_basis R N (rshift n (ord0 : 'I_1))).
Local Notation alpha := (@normal_top_last_covector R n).
Local Notation horiz := (exterior_power_map (hom_as_linear iota) n V).

(** Source for [subgraph_height_slice_orientation]: the first display
    in the proof of Federer 4.5.9(12), p. 489. Contracting the
    signed ambient top vector with DY_{n+1} gives exactly the
    coordinate n-vector transported by Delta_s. *)
Lemma subgraph_height_slice_orientation :
  exterior_reindex (addnK 1 n)
    (left_interior h2 (leq_addl n 1) ((-1) ^+ n *: top) alpha) = horiz.
Proof.
have hTuple : ord_tuple 1 = [tuple (ord0 : 'I_1)].
  by apply: eq_from_tnth => i; rewrite (ord1 i) tnth_ord_tuple.
have hVertical : exterior_algebra_map
      (hom_as_linear (@euclidean_last_injection_map R n 1))
      (component_val (e_lambda (@coordinate_basis R 1) (ord_tuple 1))) =
    exterior_generator v.
  rewrite hTuple e_lambdaE exterior_algebra_map_word /=.
  rewrite exterior_word_cons exterior_word_nil wedge_unitr.
  change (exterior_generator (@euclidean_last_injection_map R n 1
    (@coordinate_basis R 1 ord0)) = exterior_generator v).
  by rewrite current_cartesian_last_coordinate_basis.
have hWhole : wedge (component_val horiz) (exterior_generator v) =
    component_val top.
  have h := congr1 component_val
    (@current_cartesian_coordinate_orientation R n 1).
  rewrite /current_cartesian_vector_product exterior_productE in h.
  change (wedge (component_val horiz) (exterior_algebra_map
      (hom_as_linear (@euclidean_last_injection_map R n 1))
      (component_val (e_lambda (@coordinate_basis R 1) (ord_tuple 1)))) =
    component_val top) in h.
  by rewrite hVertical in h.
have hDual (i j : 'I_1) : one_hom alpha v = (if i == j then 1 else 0).
  rewrite (ord1 i) (ord1 j) /alpha one_homE eqxx.
  by rewrite /euclidean_coordinate_form one_formE
    /euclidean_scalar_coordinate_map /= /coordinate_basis ffunE eqxx.
have hNull (i : 'I_1) (x : Z) : one_hom alpha (iota x) = 0.
  rewrite /alpha one_homE /euclidean_coordinate_form one_formE.
  change ((@euclidean_block_join R n 1 (x, (0 : R_n R 1)))
    (rshift n ord0) = 0).
  by rewrite euclidean_block_join_right ffunE.
have hContract := @annihilating_block_contraction R h2 Z X
  (hom_as_linear iota) 1 (fun _ => v) (fun _ => alpha) hDual hNull n V.
have hVector : component_val (e_lambda (fun _ : 'I_1 => v) (ord_tuple 1)) =
    exterior_generator v.
  by rewrite hTuple e_lambdaE /= exterior_word_cons exterior_word_nil
    wedge_unitr.
have hForm : one_forms_wedge h2 (scalar_bilinear R) 1
    (fun _ : 'I_1 => alpha) = alpha.
  apply: (can_inj (@form_includeK R X R^o 1)).
  rewrite original_one_forms_wedge_head original_one_forms_wedge_empty.
  rewrite (@form_wedge_include R h2 X R^o _ (scalar_bilinear R) 1 0
    alpha (@zero_form R X R^o 1)).
  exact: (@alternating_unit_right R h2 X R^o (fun a b => a * b)
    (scalar_bilinear R) 1 (@mulr1 R) (form_include alpha)).
rewrite hVector hForm in hContract.
have hComm := @exterior_anticommutative R X 1 n
  (exterior_generator v) (component_val horiz)
  (exterior_generator_homogeneous v) (component_homogeneous _).
rewrite mul1n hWhole in hComm.
apply: val_inj.
change (component_val (exterior_reindex (addnK 1 n)
  (left_interior h2 (leq_addl n 1) ((-1) ^+ n *: top) alpha)) =
  component_val horiz).
rewrite exterior_reindexE left_interiorE.
have eScale : component_val ((-1) ^+ n *: top) =
    (-1) ^+ n *: component_val top by rewrite linearZ.
rewrite eScale -hComm.
exact: hContract.
Qed.
End SubgraphHeightSliceOrientation.
