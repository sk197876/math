(** OpenAI (2026), Lemma 5.3.
    Normal coordinates on a ball in an inherited chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring realfun normedtype.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  NormRegularityLocal ProductInnerDifferential NormBoundedLinearTopology
  InnerMetric InnerNorm InnerCauchy InnerNormInequalities GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerProductUP InnerProductLaws
  FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomNormBound
  HomSpaceTopology NormCoordinateSystemUP NormCoordinateTangent ContinuousOperatorUP
  NormOperatorNormUP NormRegularityBilinear TangentConeUP EuclideanSubmanifoldUP
  NormDifferentialLocal NormDifferentialFiniteCalculus NormalConeUP MetricSubsetBackground
  EuclideanRectangularAdjoint CoareaAdjointBound AdjointLaws.
From Allard Require Import AllardFiniteTangentProjector.
From OpenAI2026aer Require Import ChartCoordinates GaussianCoordinates HeightCoordinates
  HeightFrame HeightGauge NormalFrame NormalFrameDual NormalCoordinateFrame BaseDilation ShapeTrace.
From MK2 Require Import HeightNearestIdentity HeightCurvatureSecondForm HeightProjectorPairings.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessChartFrame.
Variables (R : realType) (m n : nat).
Local Notation T := (R_n R m).
Local Notation V := (R_n R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation NT := (inner_norm hA).
Local Notation N := (inner_norm hB).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation Y := (inner_metric_space hA).
Local Notation X := (inner_metric_space hB).
Variables (S : set X) (A K : set Y) (psi : T -> V) (a : T) (l k : R).
Variable j : nat.
Local Notation Z0 := (R_n R j).
Local Notation hZ := (@euclidean_inner_productP R j).
Local Notation BZ := (@euclidean_inner_product R j).
Local Notation NZ := (inner_norm hZ).
Local Notation GZ := (inner_norm_real_norm hZ).
Local Notation ZH := (Hom V Z0).
Local Notation ZN := (@euclidean_operator_norm R n j).
Local Notation ZG := (@euclidean_operator_norm_is_norm R n j).
Local Notation ZV := (Hom Z0 V).
Local Notation oz := (@euclidean_operator_norm R j n).
Local Notation gz := (@euclidean_operator_norm_is_norm R j n).
Local Notation Nor y := (inner_normal_cone N B S y).
Local Notation adj := (@euclidean_rectangular_adjoint R j n).
Local Notation trp := (@aer_normal_transpose R j n).
Variable curved : bool.
Variables (G : T -> ZV) (DG : T -> Hom T ZV).
Local Notation T0 := (aer_base_dilation a l).
Local Notation A0 := (T0 @^-1` A).
Local Notation psi0 := (fun y : T => psi (T0 y)).
Local Notation G0 := (fun y : T => G (T0 y)).
Variables p w : R.
Local Notation wc := (if curved then w else 0).
Hypotheses (lp : 0 < l) (ka : K `<=` A0)
  (flat : curved = false -> k = 0)
  (rate : w^+2 * l = k^+2* p) (kw : k <= w)
  (size : forall y, K y -> NT (T0 y) <= 4* p)
  (dg : is_norm_class_one_field NT oz A G DG)
  (image : forall y, A y -> range (G y) = Nor (psi y))
  (iso : forall y, A y -> forall v z, B (G y v) (G y z) = BZ v z)
  (bound : forall y, A y -> forall u v, N (DG y u v) <= k*NT u*NZ v)
  (connection : forall y, A y -> forall u v,
    NZ (adj (G y) (DG y u v)) <= k^+2*NT y*NT u*NZ v).

(** Source for [aer_excess_chart_frame]: blueprint eq:st:gauge-bound
    and eq:ex:moment-derivative. Apply the chain rule with
    separate radii for the test and the chart. *)
Theorem aer_excess_chart_frame :
    exists D0 : T -> Hom T ZV,
    aer_coordinate_normal_frame S A0 K psi0 l curved w G0 D0.
Proof.
have cg := (@norm_class_firstP R T ZV NT oz GT gz A G).2 (ex_intro _ DG dg).
have cls := @aer_base_preimage_class R T ZV NT oz GT gz a l A G 1 cg.
have [D0 dd] := (@norm_class_firstP R T ZV NT oz GT gz A0 G0).1 cls.
have eqn y (ky : K y) : D0 y = l *: DG (T0 y).
  have dy := @aer_base_preimage_differential R T ZV NT oz GT gz a l A G y
    (DG (T0 y)) (norm_class_one_differential dg (@ka y ky)).
  exact (norm_differential_unique GT gz (norm_class_one_differential dd (@ka y ky)) dy).
exists D0; constructor; first exact dd.
- move=> y ay; exact (@image _ ay).
- move=> y ay; exact (@iso _ ay).
- move=> y ky u v.
  rewrite (eqn y ky) !(linZ (hom_eval_linear _)) inner_normZ (gtr0_norm lp).
  apply: (le_trans (ler_wpM2l (ltW lp) (@bound _ (@ka y ky) u v))).
  have le : k <= wc by case cr: curved=> //; rewrite (flat cr).
  apply: (le_trans (ler_wpM2l (ltW lp) (ler_wpM2r (inner_norm_nonnegative hZ v)
    (ler_wpM2r (inner_norm_nonnegative hA u) le)))).
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
move=> y ky u v.
rewrite (eqn y ky) !(linZ (hom_eval_linear _)) (linZ (hom_linear _))
  inner_normZ (gtr0_norm lp).
have val := @connection _ (@ka y ky) u v.
have le := ler_wpM2r (inner_norm_nonnegative hZ v)
  (ler_wpM2r (inner_norm_nonnegative hA u) (ler_wpM2l (sqr_ge0 k) (@size _ ky))).
apply: (le_trans (ler_wpM2l (ltW lp) (le_trans val le))).
have eqr : wc^+2 * l = k^+2* p by case cr: curved=> //; rewrite (flat cr) expr0n !mul0r.
rewrite -[4*wc^+2 * l]mulrA eqr.
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

Local Notation Id := (hom_of_linear (linear_id V)).
Hypothesis surface : @is_euclidean_submanifold R n m 2 S.

(** Source for [aer_excess_chart_projection]: blueprint
    eq:st:gauge and eq:lt:height-normal. The product of
    the injection and its adjoint is normal projection. *)
Theorem aer_excess_chart_projection y (ay : A y) (sy : S (psi y)) :
    forall x, G y (adj (G y) x) =
      (Id - (set_val (aer_tangent_plane surface sy) : Hom V V)) x.
Proof.
move=> x.
pose Q := (set_val (aer_tangent_plane surface sy) : Hom V V).
have orth v w0 : B (Q v) w0 = B v (Q w0).
  by rewrite /Q aer_tangent_planeE
    (@mk2_4_2_tangent_projector_self_adjoint R n m S _ surface sy).
have normal : Nor (psi y) (x-Q x).
  move=> v tv.
  have fixed : Q v = v by rewrite /Q aer_tangent_planeE (height_projector_fixed surface sy tv).
  by rewrite (bilBl (inner_bilinear hB)) orth fixed subrr.
rewrite -(@image y ay) in normal.
have [v _ eqn] := normal.
have id : adj (G y) x = v.
  apply: (inner_vectors_ext hZ)=> u.
  have ng : Nor (psi y) (G y u) by rewrite -(@image y ay); exists u.
  have zero : Q (G y u) = 0.
    by rewrite /Q aer_tangent_planeE (mk2_height_normal_in_projector_kernel surface sy ng).
  by rewrite euclidean_rectangular_adjoint_pairing -(@iso _ ay) eqn
    (bilBr (inner_bilinear hB)) -orth zero (bil0l (inner_bilinear hB)) subr0.
by rewrite id eqn (linB (hom_eval_linear _)) hom_of_linearE.
Qed.
End ExcessChartFrame.
