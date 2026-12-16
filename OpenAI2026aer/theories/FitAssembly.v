(** OpenAI (2026), Lemma 7.1. From the correction at one scale to the family of fits *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealNormUP HilbertFormCompactness.
From OpenAI2026aer Require Import DescentScale FailureTent.
From Federer Require Import TensorUP Hom Bilinear CoveringFamilyUP
  MetricSubsetBackground MeasureSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import Section8LemmaSetting ComparisonAdaptedProjections.
From OpenAI2026aer Require Import InitialCylinder.
From OpenAI2026aer Require Import FitFamily FitAcceptance InwardFailedEntries
  TypicalPoints.
From OpenAI2026aer Require Import FitStopping GluedMinimal GluedJet GluedLayers GluedFits.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitAssembly.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variables (a : X n) (U : set (X n)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation horizontal := (fun z : X n => (p (z-a) : X m)).
Local Notation vertical := (fun z : X n => (q (z-a) : X l)).
Variables (r s M : R) (j0 : nat).
Local Notation cylinder := (@aer_cylinder R m l a p q r).
Local Notation radius := (aer_scale_radius 2 s).
Local Notation fn := (E m -> E l).
Local Notation ball u := (@metric_open_ball R (X n) a u).
Local Notation B y u := (@metric_open_ball R (X m) y u).
Local Notation height f z := (N l (vertical z-f (horizontal z))).
Local Notation threshold d := (M*(radius d)^+j0).
Variables (Q0 : nat) (a0 b0 c B0 : R).
Local Notation bad := (@aer_cylinder R m l a p q r `\` @aer_density_stratum R n m U V Q0).
Local Notation pairs := (@aer_inward_failed_pairs R n m U V T horizontal bad j0 a0 b0 c B0).
Local Notation patch := (@aer_inward_failed_patch R n m U V T horizontal bad j0 a0 b0 c B0).
Local Notation accept := (@aer_fit_accept R m l p q a U V r s M j0).
Local Notation family := (nat -> X m -> fn).
Variable valid : nat -> X m -> fn -> Prop.
Variables (h0 : nat) (C K : R).
Hypothesis frame : mk2_8_2_projections T p q.
Local Notation minimal := (@aer_glued_minimal R m l T p q frame).
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation A := (B 0 (s/4)).
Local Notation cell d x := (A `&` [set z | N m (z-x) < radius d/16]).
Local Notation region d x := (A `&` [set z | N m (z-x) < radius d]).
Local Notation u := (2*j0-1)%N.
Local Notation k := h0.+2.
Local Notation fail F := (@aer_fit_failures R m l s accept F).


(** Source for [aer_fit_assembly]: blueprint ce:fit and ce:failed.
    The induction at one centre does not use a choice at any
    other centre. Compatibility is imposed on every pair of
    constructed graphs at adjacent scales. *)
Theorem aer_fit_assembly :
  0 < r -> 0 < s <= 1 -> 2*s <= r -> 0 < C -> 0 < K -> 0 < M ->
  (forall x, N m x <= s -> exists f, valid 0%N x f) ->
  (forall d x f, N m x <= s -> valid d x f -> accept d x f ->
    exists g, valid d.+1 x g) ->
  (forall x f, N m x <= s -> valid 0%N x f -> jet A f k s K) ->
  (forall d x f, A x -> valid d x f -> minimal (cell d x) f) ->
  (forall d i x y f g, (i = d \/ i = d.+1) ->
    N m x <= s -> N m y <= s -> N m (x-y) <= radius d ->
    valid d x f -> valid i y g ->
    jet (region d x) (fun z => g z-f z) k (radius d) (C*(radius d)^+u)) ->
  (forall d y f, N m y <= s -> valid d y f -> ~ accept d y f ->
    forall w, N m (y-w) < 30*radius d -> patch w (radius d)) ->
  exists E0 : set (X m * R),
    [ /\ (forall y ell, E0 (y,ell) -> N m y+ell <= r), pairs E0 &
      @aer_glued_fits R m l T p q frame a mu h0 j0 E0 ].
Proof.
move=> rp small room cp kp Mp initial advance start exact0 overlap separate.
have sp := (andP small).1.
have [F scales] := @aer_fit_choice R m l s valid accept initial advance.
have active := @aer_fit_constructed R m l p q a U V r s M j0 valid F sp scales.
have sr : 0 < s/4 by rewrite divr_gt0.
have [_ _ _ range] := @aer_glued_base_domain R m (s/4) sr.
have inside x (ax : A x) : N m x <= s by move: ((range x).1 ax); lra.
have on d x (low : aer_tent (fail F) x <= radius d/4) :
    aer_tent (fail F) x <= radius d/2.
  have pos := (andP (@aer_fit_radius R s sp d)).1.
  by lra.
exists (fail F); split.
- exact (@aer_fit_failure_room R m l s accept F sp r room).
- exact (@aer_fit_failed_pairs R m l T p q a U V r s M j0 Q0 a0 b0 c B0 valid F
    sp scales separate).
exists s,r,C,K,M,F; split=> //.
- move=> d i di x y [sx tx] [sy ty] xy.
  exact (overlap d i x y _ _ di sx sy xy (active x d sx tx).1 (active y i sy ty).1).
- move=> x sx; apply: (start x _ sx); apply: (scales x sx 0%N).
  by move=> i; rewrite ltn0.
split.
- move=> d x ax low.
  exact (exact0 _ _ _ ax (active x d (inside _ ax) (on d x low)).1).
move=> d z bz sz az low.
exact (@aer_fit_accepted_height R m l T p q a U V r s M j0 valid F sp scales frame d z
  bz sz (inside _ az) (on d _ low)).
Qed.
End FitAssembly.
