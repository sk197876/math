(** Federer (1969), 4.1.28(3), p. 385:
    two Lipschitz maps on separated compact subsets
    of the same R^m have one ambient Lipschitz
    representative. First glue on open neighbourhoods
    by 4.1.24, p. 380, then apply the
    already proved Kirszbraun theorem, 2.10.43, p. 201. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet LipschitzUP
  CompactLipschitzGluingUP CompactLipschitzGluingExistence KirszbraunTheorem.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [compact_lipschitz_ambient_gluing_exists]: the
    common ambient map used for the finitely many
    disjoint unsigned parameter pieces in 4.1.28(3),
    p. 385. Source and target dimensions are
    unchanged, and either compact may be empty. *)
Theorem compact_lipschitz_ambient_gluing_exists (R : realType) m n
    (A B : smooth_compact_set
      (inner_norm_real_norm (@euclidean_inner_productP R m)) (fun _ => True))
    (f g : R_n R m -> R_n R n) :
  (forall x, smooth_compact_carrier A x -> smooth_compact_carrier B x -> False) ->
  @is_metric_lipschitz R
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R m)))
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))) setT f ->
  @is_metric_lipschitz R
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R m)))
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))) setT g ->
  exists F : R_n R m -> R_n R n,
    @is_metric_lipschitz R
      (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R m)))
      (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))) setT F /\
    (forall x, smooth_compact_carrier A x -> F x=f x) /\
    forall x, smooth_compact_carrier B x -> F x=g x.
Proof.
move=> hDisjoint hF hG.
pose X := R_n R m.
pose Y := R_n R n.
pose FullX := fun _ : X => True.
pose FullY := fun _ : Y => True.
pose hFullX := fun (x : X) (_ : True) =>
  norm_full_domain_interior (inner_norm (@euclidean_inner_productP R m)) x.
have [W0 [W1 [H hGlue]]] := @compact_lipschitz_gluing_exists R m n
  FullX FullX FullY hFullX hFullX A B f g hDisjoint hF hG
  (fun _ _ => Logic.I) (fun _ _ => Logic.I).
have hLocalBound := compact_lipschitz_gluing_bound hGlue.
have [F [hGlobal [hAgreement hConstant]]] := @federer_2_10_43 R m n
  (W0 `|` W1) H hLocalBound.
have hA := compact_lipschitz_gluing_contains0 hGlue.
have hB := compact_lipschitz_gluing_contains1 hGlue.
have hValueA := compact_lipschitz_gluing_values0 hGlue.
have hValueB := compact_lipschitz_gluing_values1 hGlue.
exists F; split; first exact: hGlobal.
split.
- move=> x hx; rewrite (@hAgreement x (or_introl (@hA x hx))).
  exact: (@hValueA x (@hA x hx)).
- move=> x hx; rewrite (@hAgreement x (or_intror (@hB x hx))).
  exact: (@hValueB x (@hB x hx)).
Qed.
