(** Federer (1969), 4.3.18, p. 459. After the time covector
    contracts the blowup orientation, the result lies in the
    spatial slice. Its positive multiple of the lifted orientation
    becomes the original unit orientation after normalisation. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates EuclideanBlockLinearMaps EuclideanScalarCoordinateMaps ScalarCoefficients
  GradedComponents HomogeneousHom AlgebraUP ExteriorAlgebra ExteriorGrading ExteriorMaps FiniteExteriorPowers
  ExteriorHomogeneousProducts ExteriorNorm AlternatingExtension
  OneFormProducts OneFormIdentification DualityMaps LeftInterior LeftInteriorHom
  FiniteIndependence Bilinear AnalyticChainOrientationAlgebra
  AnalyticCurrentBlowupMaps AnalyticCurrentBlowupPresentation AnalyticCurrentBlowupDifferential
  AnalyticBlowupTimeOrientationAlgebra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticBlowupTimeOrientation.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Hypotheses (hmn : (m<=n)%N) (hdm : (m.+1<=1+n)%N).
Local Notation d := (1+n)%N.
Local Notation X j := (R_n R j).
Local Notation EN j := (exterior_norm h2 (@euclidean_inner_productP R j)).
Local Notation vol j := (component_val (e_lambda (@coordinate_basis R j) (ord_tuple j))).
Local Notation I := (hom_as_linear (@euclidean_last_injection_map R 1 n)).
Local Notation P := (@euclidean_scalar_coordinate_map R d (lshift n (@ord0 0))).
Local Notation Dh := (@analytic_blowup_differential R n).
Local Notation p := (@analytic_blowup_time R n).
Local Notation fh := form_homogeneous.
Local Notation cut j := (@left_interior_hom R h2 (X j)).
Local Notation cp j k b := (@one_forms_wedge R h2 (X j) R^o _ (scalar_bilinear R)
  (1:R^o) k (fun i => one_form (b i))).
Local Notation k := (n-m)%N.
Local Notation l := (d-m.+1)%N.
Local Notation σ := ((-1:R)^+k).
Local Notation b w a := (fun i : 'I_l => hom_comp (a (cast_ord (@analytic_blowup_codimension n m) i)) (Dh w)).

Local Lemma blowup_covector_product_reindex j r s (e : r=s) (a : 'I_s -> Hom (X j) R^o) :
  (fh (cp j r (fun i => a (cast_ord e i))) : Hom (exterior_space (X j)) R^o) = fh (cp j s a).
Proof.
case: s / e a=> a.
have eA : (fun i => a (cast_ord (erefl r) i)) = a.
  apply: funext=> i; congr (a _); apply: val_inj; reflexivity.
exact: (congr1 (fun b : 'I_r -> Hom (X j) R^o =>
  (fh (cp j r b) : Hom (exterior_space (X j)) R^o)) eA).
Qed.

(** Source for [analytic_blowup_time_contraction]: the
    contraction by Dp in Federer 4.3.18, p. 459. *)
Definition analytic_blowup_time_contraction (v : exterior_power (X d) m.+1) : exterior_power (X d) m :=
  exterior_reindex (subn1 m.+1) (left_interior h2 (ltn0Sn m) v (one_form P)).

(** Source for [analytic_blowup_time_oriented_contraction]: the
    positive time fibre coefficient in Federer 4.3.18, p. 459.
    The sign converts the standard coorientation of the defining
    equations to the orientation with time first. *)
Theorem analytic_blowup_time_oriented_contraction w (a : 'I_k -> Hom (X n) R^o) :
  0 < p w -> finite_independent a -> finite_independent (b w a) ->
  exists c : R, 0 < c /\
    analytic_blowup_time_contraction (σ *: @analytic_block_zeta R h2 d m.+1 hdm (b w a)) =
    c *: exterior_power_map I m (@analytic_block_zeta R h2 n m hmn a).
Proof.
move=> hw ha hb.
pose xA := @analytic_block_xi R h2 d m.+1 hdm (b w a).
pose xB := @analytic_block_xi R h2 n m hmn a.
pose α := EN d xA.
pose β := EN n xB.
have hα : 0 < α := @analytic_block_xi_norm_positive R h2 d m.+1 hdm (b w a) hb.
have hβ : 0 < β := @analytic_block_xi_norm_positive R h2 n m hmn a ha.
pose c := (p w)^+k * β / α.
exists c; split.
  by rewrite /c divr_gt0 ?mulr_gt0 ?exprn_gt0.
have eA : component_val xA = cut d (vol d) (fh (cp d k (fun i => hom_comp (a i) (Dh w)))).
  rewrite /xA /analytic_block_xi exterior_reindexE D_upperE /analytic_block_covector.
  have eqCov := @blowup_covector_product_reindex d l k (@analytic_blowup_codimension n m)
    (fun i => hom_comp (a i) (Dh w)).
  change (cut d (vol d) (fh (cp d l (b w a))) =
    cut d (vol d) (fh (cp d k (fun i => hom_comp (a i) (Dh w))))).
  by rewrite eqCov.
have eB : component_val xB = cut n (vol n) (fh (cp n k a)).
  by rewrite /xB /analytic_block_xi exterior_reindexE D_upperE.
apply: val_inj.
change (component_val (analytic_blowup_time_contraction (σ *: (α^-1 *: xA))) =
  component_val (c *: exterior_power_map I m (β^-1 *: xB))).
rewrite /analytic_blowup_time_contraction exterior_reindexE left_interiorE !linearZ.
change (cut d (σ *: (α^-1 *: component_val xA)) (fh (one_form P)) =
  c *: (β^-1 *: exterior_algebra_map I (component_val xB))).
rewrite !(bilZl (@left_interior_hom_bilinear R h2 (X d))) eA eB.
rewrite analytic_blowup_time_unnormalized !scalerA.
have eS : σ * σ = 1 by rewrite -expr2 sqrr_sign.
have eL : σ * (α^-1 * (σ * (p w)^+k)) = (σ * σ) * ((p w)^+k * α^-1) by ring.
have eR : c * β^-1 = (p w)^+k * α^-1.
  rewrite /c; field; by repeat split; rewrite ?gt_eqF.
by rewrite eR -!mulrA eL eS mul1r.
Qed.
End AnalyticBlowupTimeOrientation.
