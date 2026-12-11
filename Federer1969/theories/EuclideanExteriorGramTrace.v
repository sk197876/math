(** Federer (1969), 5.1.9, p. 528. The trace of the i-th exterior
    power of L* L is the squared Hilbert norm of the i-th exterior
    power of L, by the adjoint law and the trace formula of 1.7.9. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import Hom TensorUP GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanLinearMaps EuclideanRectangularAdjoint
  EuclideanGramDifferentialAlgebra EuclideanExteriorGramRank
  InnerProductUP InnerExterior InnerExteriorPositivity ExteriorGrading
  ExteriorMaps ExteriorMapScaling AdjointUP ExteriorAdjoint FiniteExteriorPowers
  ExteriorIndices FiniteOrdinalBasis HomInner HomInnerTrace TraceDefinition
  GammaIntrinsic CharacteristicIdentities.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [euclidean_exterior_gram_trace]: Federer 5.1.9, p. 528,
    equality of the two summands in the area integrand formula. *)
Theorem euclidean_exterior_gram_trace (R : realType) m n q
    (L : Hom (R_n R m) (R_n R n)) :
  euclidean_exterior_gram q L =
    exterior_trace (euclidean_two_nonzero R) (@coordinate_basisP R m)
      (euclidean_gram_map L) q.
Proof.
pose h2 := euclidean_two_nonzero R.
pose hS := @exterior_inner_productP R h2 (R_n R m)
  (@euclidean_inner_product R m) (@euclidean_inner_productP R m) q.
pose hT := @exterior_inner_productP R h2 (R_n R n)
  (@euclidean_inner_product R n) (@euclidean_inner_productP R n) q.
pose hb := @finite_e_lambda_basis R m (R_n R m) (@coordinate_basis R m)
  (@coordinate_basisP R m) h2 q.
pose a := hom_as_linear (euclidean_rectangular_adjoint L).
have ha : is_adjoint (@euclidean_inner_product R m) (@euclidean_inner_product R n)
    (hom_as_linear L) a := euclidean_rectangular_adjoint_pairing L.
have hAdj := @exterior_power_adjoint R h2 (R_n R m) (R_n R n)
  (@euclidean_inner_product R m) (@euclidean_inner_product R n)
  (@euclidean_inner_productP R m) (@euclidean_inner_productP R n)
  (hom_as_linear L) a ha q.
pose f := hom_of_linear (exterior_power_map (hom_as_linear L) q).
have hAdj' : is_adjoint
    (@exterior_inner_form R h2 (R_n R m) (@euclidean_inner_product R m)
      (@euclidean_inner_productP R m) q)
    (@exterior_inner_form R h2 (R_n R n) (@euclidean_inner_product R n)
      (@euclidean_inner_productP R n) q)
    (hom_as_linear f) (exterior_power_map a q).
  exact: hAdj.
have hComp : hom_of_linear (linear_comp (exterior_power_map a q) (hom_as_linear f)) =
    hom_of_linear (exterior_power_map (hom_as_linear (euclidean_gram_map L)) q).
  apply: hom_ext=> x.
  change (exterior_power_map a q (exterior_power_map (hom_as_linear L) q x) =
    exterior_power_map (hom_as_linear (euclidean_gram_map L)) q x).
  rewrite exterior_power_map_composition.
  apply: exterior_power_map_ext=> v.
  by rewrite /a /euclidean_gram_map hom_as_linearE hom_compE.
by rewrite /euclidean_exterior_gram
  (hom_inner_adjoint_trace h2 hS hT (finite_ordinal_basis hb) f hAdj')
  (trace_basis_independent h2 (finite_ordinal_basis hb) hb) hComp /exterior_trace.
Qed.
