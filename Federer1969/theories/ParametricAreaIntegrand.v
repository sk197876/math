(** Federer (1969), 5.1.1, pp. 515–516. A parametric integrand is
    continuous in position and the exterior vector and positively
    homogeneous in the exterior vector. The area integrand is the
    exterior Hilbert norm. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology num_normedtype.
From mathcomp.analysis.normedtype_theory Require Import pseudometric_normed_Zmodule normed_module.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLinearMaps InnerNorm InnerMetric InnerNormedTopology
  ExteriorGrading ExteriorNorm InnerExteriorPositivity TopologicalProductMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Integrands.
Variable R : realType.
Variables n m : nat.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation V := (exterior_power (R_n R n) m).
Local Notation hV := (@exterior_inner_productP R (euclidean_two_nonzero R)
  (R_n R n) (@euclidean_inner_product R n) (@euclidean_inner_productP R n) m).
Local Notation VT := (inner_metric_space hV).

(** Source for [is_parametric_integrand]: Federer 5.1.1, p. 515,
    continuity and homogeneity for positive scalar multiplication.
    A predicate on the carrier records the domain in the position variable. *)
Definition is_parametric_integrand (Z : set X) (F : X -> V -> R) : Prop :=
  (forall z : (X * VT)%type, Z z.1 ->
    (fun p : (X * VT)%type => F p.1 p.2 : R^o) @
      within [set p : (X * VT)%type | Z p.1] (nbhs z) --> (F z.1 z.2 : R^o)) /\
  forall z xi r, Z z -> 0 < r -> F z (r *: xi) = r * F z xi.

(** Source for [parametric_area_integrand]: Federer 5.1.1, p. 516,
    the norm induced by the inner product on the m-th exterior power. *)
Definition parametric_area_integrand (_ : X) (xi : V) : R :=
  exterior_norm (euclidean_two_nonzero R) (@euclidean_inner_productP R n) xi.

(** Source for [parametric_area_integrandP]: Federer 5.1.1, p. 516,
    the area integrand is a positive parametric integrand. *)
Theorem parametric_area_integrandP (Z : set X) :
  is_parametric_integrand Z parametric_area_integrand /\
  forall z xi, Z z -> xi != 0 -> 0 < parametric_area_integrand z xi.
Proof.
split; last first.
  move=> z xi _ hxi; rewrite /parametric_area_integrand lt_def exterior_norm_eq0
    exterior_norm_nonnegative andbT.
  exact: hxi.
split; last first.
  move=> z xi r _ hr; rewrite /parametric_area_integrand exterior_norm_scale.
  by rewrite ger0_norm // ltW.
move=> z _.
have hn : continuous (fun xi : VT => (`|xi| : R^o)) := @norm_continuous R VT.
have hc : continuous (fun p : (X * VT)%type => (`|p.2| : R^o)).
  move=> p; apply: (@continuous_comp (X * VT)%type VT R^o (@snd X VT) _ p).
  - exact: second_projection_continuous.
  - exact: hn.
apply: cvg_within_filter; exact: hc.
Qed.
End Integrands.
