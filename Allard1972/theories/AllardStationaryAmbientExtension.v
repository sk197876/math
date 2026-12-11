(** Allard (1972), 4.2, p. 435, in the proof of 5.3.
    The finite extension by zero has the same first
    variations of compact tests in the original open
    domain. Thus local stationarity passes to the
    extension on that domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric Hom
  MetricSubsetBackground MeasureUP MeasureBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardFirstVariation AllardFirstVariationFunctional
  AllardLocalFiniteAmbient AllardRadialSmoothLocalisation AllardSuperlevelVariationOpen.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StationaryAmbientExtension.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variable G : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` G)).
Variable V : set L -> \bar R.
Local Notation W := (@allard_local_to_ambient R n k G V).
Local Notation eta := (@allard_local_total_first_variation R n k G V).
Local Notation spt g := (closure [set x : X | g x <> (0:E)]).

Theorem allard_finite_ambient_stationary :
  open G -> allard_local_varifold V -> (V setT < +oo)%E -> eta G = 0%E ->
  is_varifold W /\ is_stationary_in W G.
Proof.
move=> open_G is_V finite_V stationary.
have is_W := allard_finite_local_to_ambient_varifold open_G is_V finite_V.
split=> //; rewrite /is_stationary_in (total_first_variation_open W open_G).
apply/le_anti/andP; split.
  apply: ge_ereal_sup=> _ [g [Dg [admissible ->]]].
  have [test_g support_G norm_g] := admissible.
  have compact_spt := test_field_support_compact test_g.
  have [chi [Dchi [H [C [M [[open_H [support_H plateau]] [compact_C [C_G off_C]] _ _ _]]]]]] :=
    @allard_radial_smooth_localisation R n G (spt g) open_G compact_spt support_G.
  have H_C : H `<=` C.
    move=> x Hx; apply: contrapT=> outside.
    have same := (off_C x outside).1.
    by move/eqP: same; rewrite (plateau _ Hx) oner_eq0.
  have support_int : spt g `<=` interior C.
    move=> x gx.
    exact: (filterS H_C (open_nbhs_nbhs (conj open_H (support_H x gx)))).
  have is_cut := allard_local_base_cut_varifold is_V compact_C C_G.
  have agree A : A `<=` pi @^-1` interior C -> allard_local_base_cut V C A = W A.
    by move=> A_C; apply: allard_local_base_cut_agreement=> z Az; exact: (@interior_subset X C _ (A_C z Az)).
  have same := @slice_first_variation_locality R n k (allard_local_base_cut V C) W
    (interior C) g Dg is_cut is_W (open_interior C) agree test_g support_int.
  have bound := @first_variation_bound R n k (allard_local_base_cut V C) (interior C) g Dg 1
    is_cut test_g support_int ltr01 norm_g.
  rewrite mul1e -(total_first_variation_open _ (open_interior C))
    -(allard_local_total_first_variationE is_V compact_C C_G (@subset_refl X (interior C))) in bound.
  have sub : interior C `<=` G := subset_trans (@interior_subset X C) C_G.
  have small := le_trans bound (measure_mono (allard_local_total_first_variation_is_measure is_V) sub).
  rewrite stationary lee_fin in small.
  by rewrite -same lee_fin; exact: le_trans (ler_norm _) small.
rewrite -(total_first_variation_open W open_G).
exact: (@measure_nonnegative R X (total_first_variation W) (total_first_variation_is_measure is_W) G).
Qed.

End StationaryAmbientExtension.
