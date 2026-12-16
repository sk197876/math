# The roots of the account. ITEMS: for each numbered item of aer.tex, the declarations formalising its
# assertions, written by item_map.py from item_map.json (derived automatically on 15 December 2026, not reviewed). CITED: for a
# result cited in aer.tex (key and locator of the citation), the declarations of the cited work whose name
# carries the locator and to which the code of OpenAI2026aer refers.
ITEMS = {
    '1.1': [('OpenAI2026aer.RegularityStatement', 'aer_theorem_1_1_statement'), ('OpenAI2026aer.RegularityTheorem', 'aer_theorem_1_1')],
    '1.2': [],
    '2.1': [('OpenAI2026aer.StationaryDensity', 'aer_2_1_density_closed_balls'), ('OpenAI2026aer.StationaryDensity', 'aer_2_1_support_density'), ('OpenAI2026aer.StationaryDensity', 'aer_2_1_open_ball_mass'), ('OpenAI2026aer.MeanValue', 'aer_2_1_weak_mean'), ('OpenAI2026aer.MeanValue', 'aer_2_1_trace_mean'), ('OpenAI2026aer.MeanGradient', 'aer_2_1_weak'), ('OpenAI2026aer.MeanGradient', 'aer_2_1_mean')],
    '2.2': [('OpenAI2026aer.CurvedVariation', 'aer_curved_variation')],
    '2.3': [('OpenAI2026aer.TubeJacobian', 'aer_tube_jacobian'), ('OpenAI2026aer.TubeJacobian', 'aer_tube_jacobian_uniform'), ('OpenAI2026aer.TubeArea', 'aer_tube_area'), ('OpenAI2026aer.TubeComparison', 'aer_tube_comparison')],
    '2.4': [('OpenAI2026aer.LocalPotential', 'aer_lemma_2_4')],
    '2.5': [('OpenAI2026aer.ScalarMass', 'aer_lemma_2_5'), ('OpenAI2026aer.ScalarPropagation', 'aer_lemma_2_5_chain')],
    '2.6': [],
    '2.7': [('OpenAI2026aer.ConfigurationMajority', 'aer_lemma_2_7_majority'), ('OpenAI2026aer.LocalConfiguration', 'aer_lemma_2_7'), ('OpenAI2026aer.FixedChartConfiguration', 'aer_lemma_2_7_chart')],
    '2.8': [('OpenAI2026aer.GaussianCover', 'aer_corollary_2_8_scalar'), ('OpenAI2026aer.GaussianMass', 'aer_corollary_2_8_mass'), ('OpenAI2026aer.PolynomialDilations', 'aer_corollary_2_8_dilations'), ('OpenAI2026aer.GaussianWeights', 'aer_corollary_2_8')],
    '2.9': [('OpenAI2026aer.GaussianIdentity', 'aer_lemma_2_9')],
    '2.10': [('OpenAI2026aer.HorizontalHeight', 'aer_lemma_2_10_horizontal'), ('OpenAI2026aer.HorizontalHeight', 'aer_lemma_2_10_horizontal_flat'), ('OpenAI2026aer.NormalFlatTest', 'aer_lemma_2_10_normal_flat'), ('OpenAI2026aer.NormalCurvedTest', 'aer_lemma_2_10_normal_curved'), ('OpenAI2026aer.NormalBlockPairing', 'aer_lemma_2_10_normal_coordinates'), ('OpenAI2026aer.HeightGaussianIdentity', 'aer_lemma_2_10_gaussian'), ('OpenAI2026aer.HeightGaussianMoving', 'aer_lemma_2_10_family')],
    '3.1': [('OpenAI2026aer.SignedCurved', 'aer_theorem_3_1_curved')],
    '4.1': [('OpenAI2026aer.ContactMeasure', 'aer_lemma_4_1'), ('OpenAI2026aer.ContactMeasureDaniell', 'aer_lemma_4_1_daniell')],
    '4.2': [('OpenAI2026aer.Localisation', 'aer_lemma_4_2'), ('OpenAI2026aer.LocalisationAmbient', 'aer_lemma_4_2_measures')],
    '4.3': [('OpenAI2026aer.SeparationPhysical', 'aer_separation_physical'), ('OpenAI2026aer.SeparationUniform', 'aer_separation_uniform')],
    '5.1': [('OpenAI2026aer.ExcessEntrance', 'aer_lemma_5_1')],
    '5.2': [('OpenAI2026aer.ExcessRun', 'aer_excess_run'), ('OpenAI2026aer.ExcessRun', 'aer_excess_run_exists'), ('OpenAI2026aer.ExcessPath', 'aer_excess_path'), ('OpenAI2026aer.ExcessBank', 'aer_excess_balance')],
    '5.3': [('OpenAI2026aer.ExcessState', 'aer_excess_state'), ('OpenAI2026aer.ExcessInitialState', 'aer_excess_initial_state')],
    '5.4': [('OpenAI2026aer.ExcessRunBarrier', 'aer_excess_run_barrier')],
    '5.5': [('OpenAI2026aer.ExcessBandChoice', 'aer_excess_band_choice'), ('OpenAI2026aer.ExcessBands', 'aer_excess_bands')],
    '6.1': [('OpenAI2026aer.Witnesses', 'aer_lemma_6_1')],
    '6.2': [('OpenAI2026aer.FluxUniform', 'aer_lemma_6_2')],
    '6.3': [('OpenAI2026aer.PackingDyadic', 'aer_lemma_6_3')],
    '6.4': [('OpenAI2026aer.ChargeEuclidean', 'aer_lemma_6_4')],
    '7.1': [('OpenAI2026aer.FitInduction', 'aer_fit_induction')],
    '7.2': [('OpenAI2026aer.FailureEstimate', 'aer_lemma_7_2_for_centre')],
    '7.3': [('OpenAI2026aer.GluedOutput', 'aer_glued_comparison'), ('OpenAI2026aer.GluedOutput', 'aer_glued_construction'), ('OpenAI2026aer.GluedReduction', 'aer_glued_reduction'), ('OpenAI2026aer.CentreUniform', 'aer_centre_control'), ('OpenAI2026aer.CentreUniform', 'aer_centre_uniform')],
    '7.4': [('OpenAI2026aer.CentreEstimates', 'aer_centre_estimates'), ('OpenAI2026aer.CentreUniform', 'aer_centre_control'), ('OpenAI2026aer.CentreUniform', 'aer_centre_uniform')],
    '7.5': [('OpenAI2026aer.SurfaceRegularity', 'aer_corollary_7_5')],
    '8.1': [('OpenAI2026aer.CollarConclusion', 'aer_collar_conclusion')],
    '8.2': [('OpenAI2026aer.FrequencyBounds', 'aer_frequency_estimates'), ('OpenAI2026aer.FrequencyTube', 'aer_frequency_tube')],
    '8.3': [('OpenAI2026aer.InwardBootstrap', 'aer_bounded_inward_frequency'), ('OpenAI2026aer.InwardDoubling', 'aer_inward_energy_bound'), ('OpenAI2026aer.InwardRadii', 'aer_inward_doubling'), ('OpenAI2026aer.InwardRadii', 'aer_selected_radii'), ('OpenAI2026aer.InwardIntegral', 'aer_inward_integral'), ('OpenAI2026aer.TubeInward', 'aer_tube_inward')],
    '8.4': [('OpenAI2026aer.CentreExclusion', 'aer_centre_exclusion'), ('OpenAI2026aer.GluedPoint', 'aer_glued_point')],
}
CITED = {
}
ROOTS = []
for _v in list(ITEMS.values()) + list(CITED.values()):
    for _r in _v:
        if _r not in ROOTS: ROOTS.append(_r)
