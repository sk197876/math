(** Allard (1972), 5.1(1), pp. 443–445.
    Localise a varifold about the compact ball used in the formula.
    The weighted extension has Radon first variation on the whole
    space and preserves the original measures on a neighbourhood
    of the ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MeasureUP MeasureBasic MeasurePushforward MeasureDensity RadonMeasureUP SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional
  AllardLocalVarifolds AllardLocalFirstVariation AllardWeightedFirstVariation
  AllardWeightedVariationFinite AllardWeightedVarifoldPlateau AllardRadialSmoothLocalisation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardRadialLocalVarifold.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variable V : set L -> \bar R.
Local Notation ambient := (@allard_local_to_ambient R n k U V).
Local Notation local_variation := (@allard_local_total_first_variation R n k U V).
Local Notation cut D := (@allard_local_base_cut R n k U V D).

Theorem allard_radial_local_varifold (C : set X) :
  @allard_local_varifold R n k U V -> open U -> compact C -> C `<=` U ->
  (forall D : set X, compact D -> D `<=` U -> (local_variation D < +oo)%E) ->
  exists (W : set GB -> \bar R) (H : set X),
    [ /\ is_varifold W, is_radon_measure (total_first_variation W),
      (open H /\ C `<=` H /\ H `<=` U),
      (forall A : set GB, A `<=` pi @^-1` H -> W A = ambient A) &
      (forall A : set X, A `<=` H -> varifold_weight W A = varifold_weight ambient A) /\
      forall A : set X, A `<=` H -> total_first_variation W A = local_variation A ].
Proof.
move=> is_V open_U compact_C C_U finite_local.
have [phi [Dphi [J [D [B [[open_J [C_J one_J]] [compact_D [D_U off_D]] _ _ _]]]]]] :=
  @allard_radial_smooth_localisation R n U C open_U compact_C C_U.
have J_D : J `<=` D.
  move=> x hx; case: (pselect (D x))=> // outside.
  have zero := (off_D x outside).1.
  by move/eqP: zero; rewrite (one_J x hx) oner_eq0.
pose G := interior D.
have C_G : C `<=` G.
  by move=> x hx; exact: (filterS J_D (open_nbhs_nbhs (conj open_J (C_J x hx)))).
have G_D : G `<=` D := @interior_subset X D.
have open_G : open G := open_interior D.
have is_cut := allard_local_base_cut_varifold is_V compact_D D_U.
have [chi [Dchi [H [K [M [[open_H [C_H one_H]] [compact_K [K_G off_K]]
    [continuous_chi range_chi] [smooth_chi diff_chi] [M0 bound_Dchi]]]]]]] :=
  @allard_radial_smooth_localisation R n G C open_G compact_C C_G.
have positive_chi x : 0 <= chi x := (andP (range_chi x)).1.
have H_G : H `<=` G.
  move=> x hx; apply: K_G.
  case: (pselect (K x))=> // outside.
  have zero := (off_K x outside).1.
  by move/eqP: zero; rewrite (one_H x hx) oner_eq0.
pose W := measure_with_density (cut D) (real_total_integrand (fun z : GB => chi z.1)).
have is_W := allard_weighted_varifold is_cut continuous_chi positive_chi.
have local_measure := @allard_local_total_first_variation_is_measure R n k U V is_V.
have cut_variation_finite := le_lt_trans (@measure_mono R X local_variation local_measure G D G_D)
  (finite_local D compact_D D_U).
have G_interior : G `<=` interior D by [].
rewrite (@allard_local_total_first_variationE R n k U V is_V D G compact_D D_U G_interior)
  in cut_variation_finite.
have [_ radon_variation] := @allard_weighted_variation_finite R n k (cut D) chi Dchi G K M
  is_cut open_G cut_variation_finite compact_K K_G M0 continuous_chi range_chi smooth_chi diff_chi off_K bound_Dchi.
have [bundles weights variations] := @allard_weighted_varifold_plateau R n k (cut D) chi H
  is_cut open_H continuous_chi positive_chi one_H.
have H_U := subset_trans H_G (subset_trans G_D D_U).
exists W, H; split; [exact is_W | exact radon_variation | exact (conj open_H (conj C_H H_U)) | |].
- move=> A A_H; rewrite /W (bundles A A_H).
  apply: (@allard_local_base_cut_agreement R n k U V D A)=> z hz.
  change (D z.1).
  exact: G_D _ (H_G _ (A_H z hz)).
- split.
  + move=> A A_H; rewrite /W (weights A A_H) /varifold_weight /measure_pushforward.
    apply: (@allard_local_base_cut_agreement R n k U V D (pi @^-1` A))=> z hz.
    change (D z.1).
    exact: G_D _ (H_G _ (A_H _ hz)).
  + move=> A A_H; rewrite /W (variations A A_H).
    symmetry.
    exact: (@allard_local_total_first_variationE R n k U V is_V D A compact_D D_U (subset_trans A_H H_G)).
Qed.

End AllardRadialLocalVarifold.
