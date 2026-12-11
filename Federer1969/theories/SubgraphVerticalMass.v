(** Federer (1969), 4.5.9, p. 487. The graph orientation contracted
    by the last coordinate covector has horizontal factors. Its mass
    is bounded by the mass of its projection. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals.
From Federer Require Import Hom RealNormUP NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates EuclideanBlockLinearMaps EuclideanBlockNorms
  ExteriorGrading FiniteExteriorPowers ExteriorPowers ExteriorMaps
  ExteriorMapScaling ExteriorOperatorEstimate ExteriorHomogeneousProducts
  TensorUP ModuleQuotient AssociatedSubspace
  OperatorNormUP OneCovectorInterior OneFormIdentification AlternatingForms
  AlternatingProduct AlternatingExtension AlternatingSum Bilinear
  ScalarCoefficients SimpleElementary
  SimpleProducts SimpleCovectors DualityMaps DualityBoundary DualityAnnihilator
  TwoFormBlocks CurrentOneFormWedgeBound CurrentExteriorOperatorMassBound
  CurrentZeroDegreeExteriorLaws
  CurrentCoefficientNorms EuclideanTopCurrentMass SphereIntegralParametric
  SliceRectifiableKernelAlgebra SliceRectifiableZetaSimple NormalTopSlab
  NormalTopForms SubgraphGraphMap SubgraphGraphOrientation
  SubgraphGraphDifferential SubgraphVerticalContraction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphVerticalMass.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation NA := (fun t : R^o => `|t|).
Local Notation p := (@normal_top_projection R n).
Local Notation last := (@normal_top_last_covector R n).
Local Notation c := (@coordinate_basis R n).
Local Notation top := (e_lambda c (ord_tuple n)).
Local Notation iota := (@euclidean_first_injection_map R n 1).
Local Notation DG D := (iota + hom_comp (@subgraph_vertical R n) D).
Local Notation delta D := (positive_one_covector_interior h2 top (one_form D)).

(** Source for [subgraph_vertical_image_horizontal]: the contraction
    appearing in the graph computation in Federer 4.5.9, p. 487,
    has its factors in ker Df, where Dg is the lower inclusion.
    Supporting lemma by 1.6.1 and 1.6.3, pp. 23–25. *)
Lemma subgraph_vertical_image_horizontal (L : Hom Z R^o) :
  exterior_power_map (hom_as_linear (DG L)) d (delta L) =
  exterior_power_map (hom_as_linear iota) d (delta L).
Proof.
have [eD|hD] := eqVneq d 0%N.
  move: L; rewrite eD => L.
  set y := positive_one_covector_interior _ _ _.
  by rewrite -(exterior_zeroth_inverseK y) !exterior_power_map_zeroth_scalar.
pose a := one_form L.
have hs : simple_covector h2 a := current_one_covector_simple h2 a.
have [ea|ha] := eqVneq a 0.
  change (exterior_power_map (hom_as_linear (DG L)) d
    (positive_one_covector_interior h2 top a) =
    exterior_power_map (hom_as_linear iota) d
      (positive_one_covector_interior h2 top a)).
  by rewrite ea
    (lin0 ((@positive_one_covector_interior_bilinear R h2 Z d).2 top)) !linear0.
have hTop : top != 0.
  apply/eqP => e.
  have h := @euclidean_top_current_vector_mass_one R h2 n.
  move: h; rewrite e
    (real_seminorm_zero (@current_vector_mass_real_norm R h2 n n).1).
  by move/eqP; rewrite eq_sym oner_eq0.
have hSmall : (1 < n)%N by rewrite ltnS lt0n.
pose raw := D_upper h2 top (ltn0Sn d) a.
have hSimple : simple raw.
  exact: (@D_upper_preserves_simple R h2 Z n c
    (@coordinate_basisP R n) top 1 (ltn0Sn d) a hSmall hs).
have he : delta L = exterior_reindex (subn1 n) raw by [].
have hDelta : simple (delta L).
  rewrite he; exact: slice_rectifiable_reindex_simple hSimple.
have [t et] := hDelta; rewrite tuple_product in et.
have hL i : L (tnth t i) = 0.
  have hW : FedererSimple.T (delta L) (tnth t i).
    rewrite et; exact: product_associated_generator.
  rewrite he slice_rectifiable_reindex_associated in hW.
  have hAn := (@D_upper_associated_annihilator R h2 Z n c
    (@coordinate_basisP R n) top 1 (ltn0Sn d) a hTop ha hs (tnth t i)).1 hW.
  apply: hAn.
  exact: (@included_one_form_square R h2 Z a).
rewrite et !exterior_map_indexed_product.
congr (e_lambda _ (ord_tuple d)); apply: funext => i.
by rewrite !hom_as_linearE hom_addE hom_compE hL linear0 addr0.
Qed.

Variable f : Z -> R.
Local Notation rho x := (positive_one_covector_interior h2
  (subgraph_graph_orientation f x) last).
Local Notation projrho x := (exterior_power_map (hom_as_linear p) d (rho x)).

(** Source for [subgraph_vertical_mass_le_projection]: the pointwise
    estimate behind the variation bound for S contracted with DY_(n+1),
    Federer 4.5.9, p. 487. The original mass of the horizontal exterior
    image is bounded using the operator norm 1 of the inclusion.
    The argument includes the zeroth exterior degree. *)
Lemma subgraph_vertical_mass_le_projection x :
  @current_vector_mass R h2 (n + 1) d (rho x) <=
  @current_vector_mass R h2 n d (projrho x).
Proof.
have [hDx|hDx] := pselect (exists L : Hom Z R^o,
    has_norm_differential NZ NA setT f x L); last first.
  rewrite (subgraph_graph_orientation_undefined hDx)
    (lin0 ((@positive_one_covector_interior_bilinear R h2 X d).1 last)) linear0.
  by rewrite (real_seminorm_zero
    (@current_vector_mass_real_norm R h2 (n + 1) d).1)
    (real_seminorm_zero (@current_vector_mass_real_norm R h2 n d).1).
have [L hL] := hDx.
rewrite (@subgraph_vertical_orientation_value R h2 d f x L hL)
  subgraph_vertical_image_horizontal exterior_power_map_composition.
have hI v : NX (hom_as_linear iota v) = NZ v.
  exact: euclidean_first_injection_norm.
have hOp : is_operator_norm (@euclidean_inner_productP R n)
    (@euclidean_inner_productP R (n + 1)) (hom_as_linear iota) 1.
  split; first by move=> v; rewrite hI.
  exists (c ord0); by rewrite hI coordinate_basis_inner_norm.
have eP v : linear_comp (hom_as_linear p) (hom_as_linear iota) v =
    linear_id Z v.
  change (p (iota v) = v).
  exact: euclidean_first_block_injectionK.
rewrite (exterior_power_map_ext eP) exterior_power_map_identity.
have hMass := @current_exterior_operator_mass_bound R h2 n (n + 1)
  (hom_as_linear iota) 1 hOp d (delta L).
by rewrite expr1n mul1r in hMass.
Qed.

End SubgraphVerticalMass.
