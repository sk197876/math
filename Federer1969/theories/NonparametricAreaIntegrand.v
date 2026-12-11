(** Federer (1969), 5.1.9, pp. 527–528. Evaluate the parametric
    integrand on the top exterior image of the standard frame, and
    insert the graph differential p* + q* L. For area the squared
    norm is the Gram determinant, which expands into exterior traces. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import Hom TensorUP GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLinearMaps EuclideanBlockCoordinates EuclideanBlockLinear
  EuclideanBlockLinearMaps EuclideanRectangularAdjoint EuclideanGramDifferentialAlgebra
  Bilinear FiniteCoordinates InnerProductUP InnerProductLaws InnerNorm InnerExterior InnerExteriorPositivity
  InnerNormInequalities ExteriorGrading ExteriorMaps ExteriorMapScaling ExteriorNorm
  AdjointUP AdjointLaws ExteriorAdjoint ExteriorDeterminant ExteriorFrameUnitNorm FiniteExteriorPowers
  CharacteristicPolynomial CharacteristicIdentities EuclideanExteriorGramRank.
From Federer Require Import ParametricAreaIntegrand EuclideanExteriorGramTrace.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [parametric_integrand_on_maps]: Federer 5.1.9, p. 527,
    the tilde integrand uses the standard oriented unit top vector. *)
Definition parametric_integrand_on_maps (R : realType) m n
    (F : R_n R n -> exterior_power (R_n R n) m -> R)
    (z : R_n R n) (L : Hom (R_n R m) (R_n R n)) : R :=
  F z (exterior_power_map (hom_as_linear L) m
    (e_lambda (@coordinate_basis R m) (ord_tuple m))).

(** Source for [nonparametric_integrand]: Federer 5.1.9, p. 527,
    insert the linear graph map in the tilde integrand. *)
Definition nonparametric_integrand (R : realType) m n
    (F : R_n R (m+n) -> exterior_power (R_n R (m+n)) m -> R)
    (z : R_n R (m+n)) (L : Hom (R_n R m) (R_n R n)) : R :=
  parametric_integrand_on_maps F z
    (@euclidean_first_injection_map R m n +
      hom_comp (@euclidean_last_injection_map R m n) L).

Section GraphArea.
Variable R : realType.
Variables m n : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R n).
Local Notation W := (R_n R (m+n)).
Local Notation I := (hom_of_linear (linear_id X)).
Local Notation h2 := (euclidean_two_nonzero R).
Local Notation G L := (@euclidean_first_injection_map R m n +
  hom_comp (@euclidean_last_injection_map R m n) L).

(** Source for [nonparametric_graph_gram]: Federer 5.1.9, p. 528,
    (p* + q* L)* (p* + q* L) equals the identity plus L* L. *)
Lemma nonparametric_graph_gram (L : Hom X Y) :
  euclidean_gram_map (G L) = I + euclidean_gram_map L.
Proof.
have hx (u : X) : G L u = euclidean_block_join (u, L u).
  rewrite hom_addE hom_compE /euclidean_first_injection_map
    /euclidean_last_injection_map /= /euclidean_first_injection /euclidean_last_injection.
  apply: euclidean_block_vectors_ext.
  - move=> i; by rewrite ffunE !euclidean_block_join_left /= ffunE addr0.
  - move=> i; by rewrite ffunE !euclidean_block_join_right /= ffunE add0r.
apply: hom_ext=> v.
apply: (inner_vectors_ext (@euclidean_inner_productP R m))=> u.
rewrite /euclidean_gram_map !hom_compE euclidean_rectangular_adjoint_pairing
  !hx euclidean_block_join_inner hom_addE.
rewrite (bilDr (inner_bilinear (@euclidean_inner_productP R m)))
  hom_of_linearE euclidean_rectangular_adjoint_pairing.
by rewrite addrC.
Qed.

(** Source for [nonparametric_area_determinant]: Federer 5.1.9, p. 528,
    the square of the norm of the graph exterior map is the determinant
    of the identity plus L* L. *)
Lemma nonparametric_area_determinant (z : W) (L : Hom X Y) :
  nonparametric_integrand (@parametric_area_integrand R (m+n) m) z L ^+ 2 =
  euclidean_det (hom_as_linear (I + euclidean_gram_map L)).
Proof.
pose e := e_lambda (@coordinate_basis R m) (ord_tuple m).
pose g := G L.
pose f := hom_as_linear g.
pose a := hom_as_linear (euclidean_rectangular_adjoint g).
have ha : is_adjoint (@euclidean_inner_product R m) (@euclidean_inner_product R (m+n)) f a :=
  euclidean_rectangular_adjoint_pairing g.
have hAdj := @exterior_power_adjoint R h2 X W (@euclidean_inner_product R m)
  (@euclidean_inner_product R (m+n)) (@euclidean_inner_productP R m)
  (@euclidean_inner_productP R (m+n)) f a ha m.
change (exterior_norm h2 (@euclidean_inner_productP R (m+n)) (exterior_power_map f m e) ^+ 2 =
  euclidean_det (hom_as_linear (I + euclidean_gram_map L))).
rewrite exterior_norm_square -hAdj exterior_power_map_composition.
have he : exterior_power_map (linear_comp a f) m e =
    euclidean_det (hom_as_linear (I + euclidean_gram_map L)) *: e.
  have hGram : exterior_power_map (linear_comp a f) m e =
      exterior_power_map (hom_as_linear (euclidean_gram_map g)) m e.
    apply: exterior_power_map_ext=> v.
    by rewrite /a /f /euclidean_gram_map hom_as_linearE hom_compE.
  rewrite hGram /g nonparametric_graph_gram.
  exact: detE.
pose d := euclidean_det (hom_as_linear (I + euclidean_gram_map L)).
rewrite he (bilZr (exterior_inner_form_bilinear h2 (@euclidean_inner_productP R m) m)).
rewrite -exterior_norm_square /e euclidean_top_product_unit_norm expr1n.
change (d * 1 = d); exact: mulr1.
Qed.

(** Source for [nonparametric_area_integrandE]: Federer 5.1.9, p. 528,
    expand the determinant by 1.4.5 and identify each exterior trace
    with the corresponding Hilbert norm square. *)
Theorem nonparametric_area_integrandE (z : W) (L : Hom X Y) :
  nonparametric_integrand (@parametric_area_integrand R (m+n) m) z L =
  Num.sqrt (\sum_(i : 'I_m.+1) euclidean_exterior_gram (val i) L).
Proof.
have hExp : euclidean_det (hom_as_linear (I + euclidean_gram_map L)) =
    \sum_(i : 'I_m.+1) euclidean_exterior_gram (val i) L.
  rewrite /euclidean_det.
  have hDet := @determinant_identity_add R h2 (@pchar_num R) X m
    (@coordinate_basis R m) (@coordinate_basisP R m) (euclidean_gram_map L) 1.
  rewrite scale1r in hDet.
  rewrite hDet; apply: eq_bigr=> i _.
  by rewrite expr1n mul1r exterior_traceE euclidean_exterior_gram_trace.
rewrite -hExp -(nonparametric_area_determinant z L) sqrtr_sqr ger0_norm //.
exact: exterior_norm_nonnegative.
Qed.
End GraphArea.
