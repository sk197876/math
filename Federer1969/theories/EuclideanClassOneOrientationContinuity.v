(** Federer (1969), 4.1.31, p.389:
    the normalized differential top vector
    varies continuously along an original
    class-one injective coordinate chart. The
    actual finite-dimensional current coefficient topology
    is retained; no arbitrary selected differential appears. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals topology num_normedtype pseudometric_normed_Zmodule normed_module.
From Federer Require Import InnerExterior MetricSubsetBackground
  Hom RealNormUP NormMetric NormDifferentialUP NormClassOneUP
  InnerNorm InnerMetric InnerNormedTopology InnerExteriorPositivity HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanLinearMaps ExteriorGrading
  CurrentCoefficientNorms CurrentVectorSpaces FiniteNormEquivalence HomeomorphismUP
  InnerUnitNormalization EuclideanDifferentialOrientation EuclideanDifferentialOrientationContinuity
  EuclideanClassOneDifferentialTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope ring_scope.

(** Source for [euclidean_class_one_orientation_continuous]:
    continuity of the original local orienting
    vector, obtained by continuous top products
    and normalization only at nonzero values.
    See Federer 4.1.31, p. 389. *)
Theorem euclidean_class_one_orientation_continuous (R : realType) (h2 : (1+1:R)!=0)
    m n (A : set (R_n R m)) (f : R_n R m->R_n R n)
    (D : R_n R m->Hom (R_n R m) (R_n R n))
    (hD : is_norm_class_one_field
      (inner_norm (@euclidean_inner_productP R m))
      (inner_norm (@euclidean_inner_productP R n)) A f D)
    (hInjective : forall x,A x -> injective (D x)) :
  continuous (fun u : metric_subset
    (A : set (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R m)))) =>
    (euclidean_differential_orientation (D (set_val u)) :
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))).
Proof.
pose V := exterior_power (R_n R n) m.
pose B := @exterior_inner_form R (euclidean_two_nonzero R) (R_n R n)
  (@euclidean_inner_product R n) (@euclidean_inner_productP R n) m.
pose hB := @exterior_inner_productP R (euclidean_two_nonzero R) (R_n R n)
  (@euclidean_inner_product R n) (@euclidean_inner_productP R n) m.
pose EI := inner_metric_space hB.
pose VT := real_norm_metric_space (@current_vector_mass_real_norm R h2 n m).
have [d [e he]] := @current_vector_finite_basis R h2 n m.
have hIdentity : continuous (fun v : EI => (v : VT)).
  exact: (homeomorphism_continuous (@finite_norm_inner_homeomorphism R V B hB
    d e he (@current_vector_mass R h2 n m) (@current_vector_mass_real_norm R h2 n m))).
have hDContinuous := @euclidean_class_one_differential_continuous R m n A f D hD.
have hNorm : continuous (fun v : EI => (inner_norm hB v : R^o)).
  have -> : (fun v : EI => (inner_norm hB v : R^o))=(fun v => `|v|).
    apply: funext=> v; exact: inner_norm_topologyE.
  exact: norm_continuous.
move=> u.
pose w := euclidean_differential_top_word (D (set_val u)).
have hNonzero : w!=0 := euclidean_differential_top_word_nonzero
  (@hInjective (set_val u) (set_valP u)).
have hNormNonzero : inner_norm hB w!=0 by rewrite inner_norm_eq0.
have hNormalise : {for (w : EI),continuous
    (fun v : EI => (inner_unit_normalization hB v : EI))}.
  apply: continuousZ; last by move=> W hW; exact: hW.
  exact: (continuousV hNormNonzero (hNorm w)).
have hWord := continuous_comp (hDContinuous u)
  (@euclidean_differential_top_word_continuous R m n (D (set_val u))).
have hNormal := continuous_comp hWord hNormalise.
exact: (continuous_comp hNormal (hIdentity (inner_unit_normalization hB w))).
Qed.
